module
public import Graft.Charge
public import Proof.Spec.Costs
@[expose] public section
/-!
# Verification time for arbitrary bytes
The permutation count is exact on acceptance and upper-bounds every rejection.
-/
noncomputable section
namespace Graft
open leanSphincs.Transfer leanSphincs.Model OracleComp OracleSpec
open scoped Classical
variable {p : Profile} [Layout p] [ShortInputs p]
namespace Wire
open leanSphincs.Spec (LiftsC)
def VerifiesWithin (p : Profile) [Layout p] (e : p.eth) (calls : ℕ) : Prop :=
  ∀ (k : Bytes) (m : Message) (sig : Bytes),
    Pr{let out ← runWithRandomPermutation
         (withQueryCost permutationCallCost ((scheme p e).verify k m sig))}[
        calls < out.2 ∨ (out.1 = true ∧ out.2 ≠ calls)] = 0

theorem verified_cost : VerifiesWithin p ShortInputs.eth p.permutations := by
  intro k m sig
  refine leanSphincs.Spec.prEvent_runWithRandomPermutation_eq_zero _ _ fun π => ?_
  simp only [scheme,encode]
  split
  · rename_i a s ha hs
    let msg := message (ShortInputs.eth (p:=p)) m
    have h := Rpm.lift_algo π (verify a msg s)
    unfold LiftsC at h
    change Pr{let out ← simulateQ (permutationImpl π) (withQueryCost permutationCallCost
      (Rpm.overPi (verify a msg s)))}[
        p.permutations < out.2 ∨ (out.1 = true ∧ out.2 ≠ p.permutations)] = 0
    rw [h]
    have le := verify_charge (Rpm.fixedTable π p) a s msg
    have eq := exact_charge (Rpm.fixedTable π p) a s msg
    have bad : ¬((Rpm.result π (verify a msg s)).run.1 = true ∧
        (Rpm.result π (verify a msg s)).run.2 ≠ p.permutations) :=
      fun b => b.2 (eq b.1)
    have nlt : ¬p.permutations < (Rpm.result π (verify a msg s)).run.2 := Nat.not_lt.mpr le
    simp [nlt,bad]
  · simp [leanSphincs.Signing.withQueryCost_pure]

end Wire
end Graft
end
end
