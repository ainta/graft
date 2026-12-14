module
public import Proof.Transfer.Users

@[expose] public section

/-!
# The all-calls mode of the upstream security statement

In the game with one user, every signing request is for the target
user. An adversary of the one-key auxiliary game can send all of its
requests to index zero. This gives the converse of the upstream
single-key to one-user implication and lets us apply its multi-user
guessing reduction.
-/

noncomputable section
namespace Graft
open leanSphincs.Model leanSphincs.Transfer
open OracleComp OracleSpec ENNReal

namespace AllCalls

variable {S P K M T A : Type}

def toUser : QueryImpl (OneKeyOracles M T)
    (OracleComp (RandomPermutationOracles + SigningOracle 1 M T))
  | .inl t => liftM ((RandomPermutationOracles + SigningOracle 1 M T).query (.inl t))
  | .inr m => liftM ((RandomPermutationOracles + SigningOracle 1 M T).query (.inr (0,m)))

theorem simulate_back (a : OracleComp (OneKeyOracles M T) A) :
    simulateQ toOneKey (simulateQ toUser a) = a := by
  induction a using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t f ih =>
    rcases t with t | m <;>
      simp only [simulateQ_bind,simulateQ_spec_query,toUser,toOneKey,ih]

def single (a : P → OracleComp (OneKeyOracles M T) (M × T)) :
    Adversary 1 P M T :=
  fun pk => (fun z => (0,z)) <$> simulateQ toUser (a (pk 0))

theorem oneKey_single (a : P → OracleComp (OneKeyOracles M T) (M × T)) :
    oneKeyAdversary (single a) = a := by
  funext pk
  simp only [oneKeyAdversary,single,simulateQ_map,simulate_back,Functor.map_map]
  exact id_map _

/-- Target selection occurs after the adversary has returned its claim. -/
theorem before_target (scheme : SignatureScheme S P K M T) {n : ℕ}
    (keys : Fin n → K)
    (a : OracleComp (RandomPermutationOracles + SigningOracle n M T) A)
    (L : QueryLog (SigningOracle n M T)) (C : QueryCounts) (hc : C .signTarget = 0)
    (z) (hz : z ∈ support ((simulateQ (countedOracles scheme keys) a).run (L,C))) :
    z.2.2 .signTarget = 0 := by
  induction a using OracleComp.inductionOn generalizing L C with
  | pure x =>
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact hc
  | query_bind t f ih =>
    rcases t with t | ⟨u,m⟩
    · rw [usersRun_query_bind_inl,mem_support_bind_iff] at hz
      obtain ⟨x,_,hx⟩ := hz
      exact ih x _ _ (by simp [QueryCounts.single,hc]) hx
    · rw [usersRun_query_bind_inr,mem_support_bind_iff] at hz
      obtain ⟨x,_,hx⟩ := hz
      exact ih x.1 _ _ (by simp [QueryCounts.single,hc]) hx

variable [DecidableEq M] [DecidableEq T]

/-- This direction of the comparison holds for any number of users. -/
theorem target_le_sign (scheme : SignatureScheme S P K M T) {n : ℕ}
    (a : Adversary n P M T) (r : GameResult)
    (hr : r ∈ support (forgeryGame scheme a)) :
    r.counts .signTarget ≤ r.counts .sign := by
  rw [forgeryGame,mem_support_bind_iff] at hr
  obtain ⟨keys,_,hr⟩ := hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨z,hz,hr⟩ := hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨v,_,hr⟩ := hr
  rw [support_pure,Set.mem_singleton_iff] at hr
  subst r
  have ht := before_target scheme _ _ [] 0 rfl z hz
  have h := sign_eq_length_of_mem_support scheme _ _ [] 0 rfl z hz
  simp only [QueryCounts.single,Pi.add_apply,ne_eq,reduceCtorEq,not_false_eq_true,
    Pi.single_eq_of_ne,Pi.single_eq_same,add_zero,h,ht,zero_add]
  exact List.countP_le_length

theorem single_user (scheme : SignatureScheme S P K M T)
    {r b : ℕ} {mode : Finset QueryKind}
    (h : StronglyUnforgeable scheme 1 [({.signTarget},r)] mode b) :
    leanSphincs.Model.SingleUser.StronglyUnforgeable scheme r mode b := by
  intro q hq a
  refine le_trans ?_ (h 1 le_rfl le_rfl q hq (single a))
  conv_lhs =>
    rw [leanSphincs.Model.SingleUser.advantage,← oneKey_single a,← forgeryGame_one,
      runWithRandomPermutation_map,prEvent_map]
  rw [advantage]
  refine prEvent_mono_of_support _ _ _ ?_
  intro z hz hw
  refine ⟨hw.1,hw.2.1,?_⟩
  intro pair hp
  obtain rfl := List.mem_singleton.mp hp
  simp only [QueryCounts.work,Finset.sum_singleton]
  exact (target_le_sign scheme _ z (support_simulateQ_run'_subset _ _ _ hz)).trans hw.2.2

end AllCalls

theorem all_calls {S P K M T : Type} [DecidableEq M] [DecidableEq T] [Inhabited K]
    (scheme : SignatureScheme S P K M T) {r b : ℕ}
    (h : StronglyUnforgeable scheme 1 [({.signTarget},r)] {.direct,.verifier} b)
    (k : ℕ) :
    StronglyUnforgeable scheme (2^k) [({.signTarget},r)]
      {.direct,.keygen,.signer,.verifier} (b-k) :=
  stronglyUnforgeable_users scheme (by decide)
    (leanSphincs.Transfer.SingleUser.stronglyUnforgeable_mono_mode scheme (by decide)
      (AllCalls.single_user scheme h)) k _ le_rfl

end Graft
end
end
