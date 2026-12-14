module
public import Graft.Transfer

@[expose] public section

/-!
# Security in the two requested modes of the upstream experiment

The adversary need not have a worst-case cost bound. We count successful
runs within the chosen budget and truncate only after accounting for
the cost of their final verification. The quota applies only to the
user named by the forgery.
-/

noncomputable section
namespace Graft.Rpm

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer
open leanSphincs.MultiUser
open scoped Classical

variable {p : Profile} [Layout p] {n q s r : ℕ}

def singleMode : Finset QueryKind := {.direct,.verifier}
def manyMode : Finset QueryKind := {.direct,.sign,.verifier}
def quota (r : ℕ) : List (Finset QueryKind × ℕ) := [({.signTarget},r)]

theorem single_work (c : QueryCounts) :
    c.work singleMode = c .direct + c .verifier := Finset.sum_pair (by decide)

theorem many_work (c : QueryCounts) :
    c.work manyMode = c .direct + (c .sign + c .verifier) := by
  rw [QueryCounts.work,manyMode,Finset.sum_insert (by decide),Finset.sum_pair (by decide)]

def bound (p : Profile) (n r q s : ℕ) :=
  romBound p n r q + loss (total p n q s)

theorem pathBound_le (p : Profile) (n r q s : ℕ) (h : p.verifyCalls ≤ q) :
    pathBound p n r (q-p.verifyCalls) s ≤ bound p n r q s := by
  rw [pathBound,bound,Nat.sub_add_cancel h]
  refine add_le_add le_rfl ?_
  have ht : total p n (q-p.verifyCalls) s ≤ total p n q s := by
    unfold total
    omega
  unfold loss
  gcongr

variable [Nonempty (Challenge p)] [Nonempty (WotsWord p)]

theorem mode_bound (eth : p.eth) (hr : r ≤ 2^(8*p.msgBytes))
    (mode : Finset QueryKind) (a : PiMain p n)
    (counts : ∀ z ∈ support (forgeryGame (scheme p) a),
      z.counts.work mode ≤ q → z.counts .signTarget ≤ r →
      z.counts .direct + z.counts .verifier ≤ q ∧ z.counts .sign ≤ s) :
    advantage (scheme p) (quota r) mode q a ≤ min 1 (bound p n r q s) := by
  refine le_min (prEvent_le_one _) ?_
  unfold advantage
  have hwin (σ : Pi) (z : GameResult) (hz : z ∈ support
      (simulateQ (permutationImpl σ) (forgeryGame (scheme p) a)))
      (h : z.won = true ∧ z.counts.work mode ≤ q ∧
        ∀ b ∈ quota r, z.counts.work b.1 ≤ b.2) :
      p.verifyCalls ≤ q ∧ z.won = true ∧ z.counts .direct ≤ q-p.verifyCalls ∧
        z.counts .sign ≤ s ∧ z.counts .signTarget ≤ r := by
    have ht := h.2.2 _ List.mem_cons_self
    simp only [QueryCounts.work,Finset.sum_singleton] at ht
    have hv := le_verifier_of_users_win (accept_cost p) σ a z hz h.1
    obtain ⟨hd,hs⟩ := counts z (support_simulateQ_subset _ _ hz) h.2.1 ht
    exact ⟨by omega,h.1,by omega,hs,ht⟩
  by_cases hv : p.verifyCalls ≤ q
  · refine le_trans (prEvent_runWithRandomPermutation_le _ _ _ _ ?_)
      ((cut_paths eth hr a (q-p.verifyCalls) s).trans (pathBound_le p n r q s hv))
    exact fun σ => prEvent_mono_of_support _ _ _ fun z hz hw => (hwin σ z hz hw).2
  · refine le_trans (prEvent_runWithRandomPermutation_le _ (forgeryGame (scheme p) a)
      _ (fun _ => False) ?_) (le_trans ?_ bot_le)
    · exact fun σ => prEvent_mono_of_support _ _ _ fun z hz hw => hv (hwin σ z hz hw).1
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ => id).le

theorem single_bound (eth : p.eth) (hr : r ≤ 2^(8*p.msgBytes)) (a : PiMain p 1) :
    advantage (scheme p) (quota r) singleMode q a ≤ min 1 (bound p 1 r q r) := by
  refine mode_bound eth hr _ _ ?_
  intro z hz hw ht
  rw [single_work] at hw
  exact ⟨hw,(sign_le_signTarget_of_mem_support _ _ _ hz).trans ht⟩

theorem many_bound (eth : p.eth) (hr : r ≤ 2^(8*p.msgBytes)) (a : PiMain p n) :
    advantage (scheme p) (quota r) manyMode q a ≤ min 1 (bound p n r q q) := by
  refine mode_bound eth hr _ _ ?_
  intro z _ hw _
  rw [many_work] at hw
  constructor <;> omega

end Graft.Rpm
end
end
