module
public import Graft.Hashing
public import Proof.Spec.LiftCount
public import Proof.Transfer.VerifierMode

@[expose] public section

/-!
# Interpreting and counting every operation over a fixed permutation

The counts are obtained from the upstream Keccak absorb and squeeze
lemmas. They agree with the typed transcript term by term for every
fixed permutation. Consequently an accepting verifier always spends at
least one public permutation call per typed hash invocation.
-/

noncomputable section
namespace Graft.Rpm

open OracleComp OracleSpec leanSphincs.Model leanSphincs.Transfer
open leanSphincs.Keccak
open leanSphincs.Spec (LiftsC Counted)
open scoped Classical

abbrev Pi := Equiv.Perm KeccakState

variable (σ : Pi)

def kVal (m : Bytes) : DigestBytes :=
  Digest256.toBytes (Id.run (keccak256With (fun x => pure (σ x)) m))

def xVal (m : Bytes) (b : ℕ) : Vector UInt8 b :=
  Id.run (shake256With (fun x => pure (σ x)) m b)

theorem lift_k (m : Bytes) :
    LiftsC σ (keccak256OverPermutation m) (kVal σ m, m.length / 136 + 1) :=
  ((LiftsC.absorbWith _ _ _ _).bind fun _ => LiftsC.of_pure _).map Digest256.toBytes

theorem lift_x (m : Bytes) (b : ℕ) :
    LiftsC σ (shake256OverPermutation m b)
      (xVal σ m b, m.length / 136 + 1 + (b-1) / 136) :=
  (LiftsC.absorbWith _ _ _ _).bind fun _ =>
    (LiftsC.squeezeWith _ _).bind fun _ => LiftsC.of_pure _

def lengthKey {p : Profile} [Layout p] (x : Input p) : Read :=
  ⟨x.read,Nat.lt_succ_of_le x.read_bound⟩

def fixedTable (p : Profile) [Layout p] : Table p :=
  fun x => if x.usesX then
    (0,reader.rd (lengthKey x) (xVal σ x.bytes x.read).toList)
  else (Bytes.digest (kVal σ x.bytes),0)

variable {p : Profile} [Layout p] {X : Type}

def weight (x : Input p) : ℕ :=
  x.bytes.length / 136 + 1 + (if x.usesX then (x.read - 1) / 136 else 0)

theorem positive (x : Input p) : 1 ≤ weight x := by
  unfold weight
  omega

theorem rd_cut (k : Read) (xs : Bytes) (h : xs.length ≤ k.val) :
    Expansion.cut k.val (reader.rd k xs) = reader.rd k xs := by
  funext i
  by_cases hi : i.val < k.val
  · exact ite_eq_left hi
  · rw [Expansion.cut,ite_eq_right hi]
    change 0 = xs[i.val]?.getD 0
    rw [List.getElem?_eq_none (h.trans (Nat.le_of_not_lt hi))]
    rfl

theorem fixed_view (x : Input p) :
    x.view (fixedTable σ p x) = fixedTable σ p x := by
  cases h : x.usesX <;>
    simp only [Input.view,fixedTable,h,Bool.false_eq_true,ite_false,ite_true]
  exact Prod.ext rfl (rd_cut (lengthKey x) _ (by simp [lengthKey]))

def overHash (x : Input p) :=
  simulateQ (twoHashOverPermutation Bytes.digest reader.len reader.rd) (hash x)

theorem lift_hash (x : Input p) :
    LiftsC σ (overHash x) (x.view (fixedTable σ p x),weight x) := by
  rw [fixed_view]
  cases h : x.usesX <;>
    simp only [overHash,hash,fixedTable,weight,h,Bool.false_eq_true,ite_false,ite_true,
      simulateQ_map,simulateQ_spec_query,twoHashOverPermutation]
  · exact ((lift_k σ _).map Bytes.digest).map (fun d => (d,0))
  · exact ((lift_x σ _ x.read).map (fun v => reader.rd (lengthKey x) v.toList)).map
      (fun y => (0,y))

def result (a : Algo p X) : Counted X :=
  (eval (fixedTable σ p) a,((traceH (fixedTable σ p) a).map weight).sum)

theorem lift_algo (a : Algo p X) : LiftsC σ (overPi a) (result σ a) := by
  induction a using OracleComp.inductionOn with
  | pure x =>
    simp only [overPi,compile,result,simulateQ_pure,eval_pure,traceH_pure,
      List.map_nil,List.sum_nil]
    exact LiftsC.of_pure _
  | query_bind x k ih =>
    change LiftsC σ (overPi (ask x >>= k)) (result σ (ask x >>= k))
    have he : overPi (ask x >>= k) = (overHash x >>= fun y => overPi (k y)) := by
      simp only [overPi,overHash,compile,ask,simulateQ_bind,simulateQ_spec_query]
    rw [he]
    refine LiftsC.of_eq ((lift_hash σ x).bind ih) ?_
    simp only [result,eval_bind,eval_ask,traceH_query_bind,List.map_cons,List.sum_cons]
    rfl

theorem result_cost (a : Algo p X) :
    (traceH (fixedTable σ p) a).length ≤ (result σ a).2 := by
  unfold result
  generalize traceH (fixedTable σ p) a = l
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    have := positive x
    omega

theorem accept_cost (p : Profile) [Layout p] :
    AcceptCost (scheme p) p.verifyCalls := by
  intro σ pk m sig out hout h
  have hl := lift_algo σ (Graft.verify pk m sig)
  unfold LiftsC at hl
  change out ∈ support (simulateQ (permutationImpl σ)
    (withQueryCost permutationCallCost (overPi (Graft.verify pk m sig)))) at hout
  rw [hl,support_pure,Set.mem_singleton_iff] at hout
  subst out
  rw [← verify_accept pk sig (fixedTable σ p) m h]
  exact result_cost σ _

end Graft.Rpm
end
end
