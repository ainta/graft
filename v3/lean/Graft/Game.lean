module
public import Graft.Play

@[expose] public section

/-!
# Deterministic multi-user games

The adversary receives all public keys, makes adaptive public queries
and signing requests, then returns a user, a message and a signature.
The final verifier is included in the same transcript. Only requests
to the proposed target count towards the signing quota.
-/

noncomputable section
namespace Graft
open OracleComp OracleSpec leanSphincs.Model leanSphincs.Transfer
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ} {X : Type}

def asPublic : QueryImpl (HashSpec p) (Script p n) :=
  fun q => q.view <$> (liftM ((Interface p n).query (.inl q)) : Script p n Expansion.Answer)

def inspected (a : Strategy p n) (keys : Public p n) : Script p n (Claim p n × Bool) := do
  let f ← a keys
  let ok ← simulateQ asPublic (verify (keys f.1) f.2.1 f.2.2)
  pure (f,ok)

theorem asPublic_bind (t : Input p) (k : Expansion.Answer → Algo p X) :
    simulateQ (asPublic (n := n)) (ask t >>= k) =
      liftM ((Interface p n).query (.inl t)) >>= fun y => simulateQ asPublic (k (t.view y)) := by
  rw [simulateQ_bind,ask,simulateQ_spec_query]
  simp only [asPublic,bind_map_left]
  rfl

theorem asPublic_counts (a : Algo p X) {q : ℕ} (h : Bounded a q) :
    QueryCostAtMost (simulateQ (asPublic (n := n)) a) (Play.charge Move.direct) q ∧
    QueryCostAtMost (simulateQ (asPublic (n := n)) a) (Play.charge Move.sign) 0 := by
  induction a using OracleComp.inductionOn generalizing q with
  | pure y => rw [simulateQ_pure]; exact ⟨isWeightBound_pure _ _ _,isWeightBound_pure _ _ _⟩
  | query_bind t k ih =>
    rw [Bounded,isWeightBound_query_bind_iff] at h
    change QueryCostAtMost (simulateQ _ (ask t >>= k)) _ _ ∧
      QueryCostAtMost (simulateQ _ (ask t >>= k)) _ _
    rw [asPublic_bind,isWeightBound_query_bind_iff,isWeightBound_query_bind_iff]
    exact ⟨⟨h.1,fun y => (ih _ (h.2 _)).1⟩,⟨le_rfl,fun y => (ih _ (h.2 _)).2⟩⟩

theorem public_run (D : Handler p n) (H : Table p)
    (h : ∀ P q, D P (.inl q) = H q) (a : Algo p X) (P : Past p n) :
    play D (simulateQ asPublic a) P =
      (eval H a, P ++ (traceH H a).map Sum.inl) := by
  induction a using OracleComp.inductionOn generalizing P with
  | pure y => simp
  | query_bind t k ih =>
    change play D (simulateQ asPublic (ask t >>= k)) P =
      (eval H (ask t >>= k),P ++ (traceH H (ask t >>= k)).map Sum.inl)
    rw [asPublic_bind,Play.query,h,ih,eval_bind,eval_ask,traceH_query_bind]
    simp

namespace Game

variable (a : Strategy p n)

def keys (S : Seeds n) (H : Table p) (u : Fin n) := eval H (keygen p (S u))

def real (S : Seeds n) (H : Table p) : Handler p n
  | _, .inl q => H q
  | _, .inr (u,msg) => eval H (sign (keys S H u).2 msg)

def shadow (w : World p n) : Handler p n
  | P, .inl q => w.reply P q
  | P, .inr (u,msg) => Vault.signed w.K u (eval w.H (subject msg)) (slot w.H P u msg)

abbrev Outcome (p : Profile) [Layout p] (n : ℕ) := (Claim p n × Bool) × Past p n

def phase (S : Seeds n) (H : Table p) :=
  play (real S H) (a fun u => (keys S H u).1) []

def run (S : Seeds n) (H : Table p) : Outcome p n :=
  play (real S H) (inspected a fun u => (keys S H u).1) []

def compareRun (w : World p n) : Outcome p n :=
  play (shadow w) (inspected a (Vault.pk w.K)) []

def trace (w : World p n) := (compareRun a w).2

def wins (r : ℕ) (S : Seeds n) (H : Table p) : Prop :=
  let o := run a S H
  let f := o.1.1
  o.1.2 = true ∧ requests o.2 f.1 ≤ r ∧
    (.inr (f.1,f.2.1) ∈ o.2 → eval H (sign (keys S H f.1).2 f.2.1) ≠ some f.2.2)

theorem run_eq (S : Seeds n) (H : Table p) :
    run a S H =
      let t := phase a S H
      let f := t.1
      let check := verify (keys S H f.1).1 f.2.1 f.2.2
      ((f,eval H check),t.2 ++ (traceH H check).map Sum.inl) := by
  rw [run,inspected,Play.bind,Play.bind,Play.pure_run]
  simp only [public_run (real S H) H (fun _ _ => rfl)]
  rfl

theorem run_verified (S : Seeds n) (H : Table p) :
    let o := run a S H
    let f := o.1.1
    let check := verify (keys S H f.1).1 f.2.1 f.2.2
    eval H check = o.1.2 ∧ traceH H check ⊆ calls o.2 := by
  rw [run_eq]
  refine ⟨rfl,?_⟩
  intro q hq
  exact call_mem.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩))

theorem requests_append (P : Past p n) (u : Fin n) (qs : List (Input p)) :
    requests (P ++ qs.map Sum.inl) u = requests P u := by
  unfold requests
  rw [List.countP_append]
  induction qs with
  | nil => simp
  | cons _ _ _ => simp [Move.forUser]

theorem wins_phase (r : ℕ) (S : Seeds n) (H : Table p) :
    wins a r S H ↔
      let t := phase a S H
      let f := t.1
      eval H (verify (keys S H f.1).1 f.2.1 f.2.2) = true ∧ requests t.2 f.1 ≤ r ∧
      (.inr (f.1,f.2.1) ∈ t.2 → eval H (sign (keys S H f.1).2 f.2.1) ≠ some f.2.2) := by
  rw [wins,run_eq]
  simp only [requests_append,List.mem_append,List.mem_map,reduceCtorEq,and_false,
    exists_false,or_false]

theorem counts {q s : ℕ} (h : Funds a q s) (w : World p n) :
    (trace a w).countP Move.direct ≤ q + p.verifyCalls ∧ (trace a w).countP Move.sign ≤ s := by
  let pk := Vault.pk w.K
  have hd : QueryCostAtMost (inspected a pk) (Play.charge Move.direct) (q + p.verifyCalls) := by
    apply (h.hashes pk).bind
    intro f
    rw [bind_pure_comp]
    exact isWeightBound_map _ (asPublic_counts _ (verify_bound _ _ _)).1
  have hs : QueryCostAtMost (inspected a pk) (Play.charge Move.sign) s := by
    rw [← Nat.add_zero s]
    apply (h.signs pk).bind
    intro f
    rw [bind_pure_comp]
    exact isWeightBound_map _ (asPublic_counts _ (verify_bound _ _ _)).2
  exact ⟨(Play.count (shadow w) [] _ _ hd).trans (Nat.zero_add _).le,
    (Play.count (shadow w) [] _ _ hs).trans (Nat.zero_add _).le⟩

theorem length {q s : ℕ} (h : Funds a q s) (w : World p n) :
    (trace a w).length ≤ (q + p.verifyCalls) + s := by
  have eq : ∀ P : Past p n, P.length = P.countP Move.direct + P.countP Move.sign := by
    intro P
    induction P with
    | nil => rfl
    | cons x P ih =>
      cases x <;> simp [List.countP_cons,Move.direct,Move.sign,Sum.isLeft,Sum.isRight] at ih ⊢ <;> omega
  rw [eq]
  have hc := counts a h w
  exact Nat.add_le_add hc.1 hc.2

end Game
end Graft
end
end
