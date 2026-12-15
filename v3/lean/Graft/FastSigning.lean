module
public import Graft.FastTime
@[expose] public section
/-!
# A signing latency bound in the upstream model

The rare-event bound is uniform in all signing contexts, so the theorem
does not have to charge the adversary's previous requests. The second
form uses exactly the upstream failure function for ease of comparison.
-/
noncomputable section
namespace Graft.Fast
open leanSphincs.Model leanSphincs.Transfer leanSphincs.Signing leanSphincs.MultiUser.Cover
open OracleComp OracleSpec ENNReal
open scoped Classical
variable {p : Profile} [Layout p] [ShortInputs p] {u v : ℕ}

abbrev Chooser := Bytes → OracleComp
  (RandomPermutationOracles + (Wire.Message →ₒ Option Bytes)) Wire.Message

theorem fixed_sign (p : Profile) [Layout p] [ShortInputs p] (u v : ℕ)
    (a : Chooser) (π : Rpm.Pi) :
    Pr{let out ← simulateQ (permutationImpl π)
        (signingCostGame (scheme p ShortInputs.eth) a)}[
         out.1 = none ∨ p.signLimit u v < out.2] ≤ mark (slow p u v π) := by
  by_cases hg : slow p u v π
  · rw [mark,ite_eq_left hg]
    exact prEvent_le_one _
  rw [signingCostGame,simulateQ_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ ?_
  intro seed
  rw [simulateQ_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ ?_
  rintro ⟨pk,sk⟩
  rw [simulateQ_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ ?_
  intro m
  have ht := sign_time π hg sk (Wire.message ShortInputs.eth m)
  have hne : eval (Rpm.fixedTable π p) (sign sk (Wire.message ShortInputs.eth m)) ≠ none := ht.1
  have hle := Nat.not_lt.mpr ht.2
  simp only [scheme,Wire.encode,typed,withQueryCost_map,simulateQ_map,counted,map_pure]
  simp [hne,hle,mark,hg]

theorem uniform_sign (h : Trials p u v) (a : Chooser) :
    Pr{let out ← runWithRandomPermutation (signingCostGame (scheme p ShortInputs.eth) a)}[
         out.1 = none ∨ p.signLimit u v < out.2] ≤ (2:ℝ≥0∞)⁻¹ ^ 160 := by
  refine le_trans ?_ (slow_bound h)
  rw [(runWithRandomPermutation_evalDistEq _).prEvent_eq
        (fun (out : Option Bytes × ℕ) => out.1 = none ∨ p.signLimit u v < out.2),
    prEvent_bind_eq_sum_fintype,uniformPermutation]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton]
  rw [← Finset.mul_sum,prob,average,ENNReal.div_eq_inv_mul]
  exact mul_le_mul_right (Finset.sum_le_sum (fun π _ => fixed_sign p u v a π)) _

theorem signing (h : Trials p u v) (quota : ℕ) :
    SignsWithin (scheme p ShortInputs.eth) quota (p.signLimit u v)
       (fun _ => (2:ℝ≥0∞)⁻¹ ^ 160) :=
  fun _ a _ _ => uniform_sign h a

theorem comparison (h : Trials p u v) (quota : ℕ) :
    SignsWithin (scheme p ShortInputs.eth) quota (p.signLimit u v)
        (fun q => ((q:ℝ≥0∞)+1)*(2:ℝ≥0∞)⁻¹ ^ 160) := by
  intro q a _ _
  exact (uniform_sign h a).trans (le_mul_of_one_le_left' (le_add_self))

end Graft.Fast
end
end

