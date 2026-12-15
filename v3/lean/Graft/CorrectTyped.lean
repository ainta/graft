module
public import Graft.CorrectContexts
public import Model.Correctness

@[expose] public section

/-!
# GP5 correctness in the upstream random permutation game

The chosen seed and message can depend on arbitrary oracle calls before
the adversary commits to them. The numerical bound used here is the
upstream correctness target. The proof in fact does not use a restriction
on those calls.
-/

noncomputable section
namespace Graft.Correct
open OracleComp OracleSpec leanSphincs.Model leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

variable {p : Profile} [Layout p]

def failure (q : ℕ) : ℝ≥0∞ := (q:ℝ≥0∞)^2 / 2^436

theorem fixed_bound (a : OracleComp RandomPermutationOracles (Seed × Tx p)) (π : Rpm.Pi) :
    Pr{let accepted ← simulateQ (permutationImpl π) (correctnessGame (Rpm.scheme p) a)}[accepted = false] ≤ mark (bad p π) := by
  by_cases he : bad p π
  · rw [mark,ite_eq_left he]
    exact prEvent_le_one _
  rw [correctnessGame,simulateQ_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ ?_
  rintro ⟨s,msg⟩
  obtain ⟨σ,hs⟩ := success π he s msg
  have hv := Graft.correctness (Rpm.fixedTable π p) s msg σ hs
  simp only [Rpm.scheme,simulateQ_bind,Rpm.fixed_eval,pure_bind,hs,hv]
  simp [mark,he]

theorem unrestricted (h : Bounds p) {q : ℕ} (hq : 1 ≤ q)
    (a : OracleComp RandomPermutationOracles (Seed × Tx p)) :
    Pr{let accepted ← runWithRandomPermutation (correctnessGame (Rpm.scheme p) a)}[accepted = false] ≤ failure q := by
  refine le_trans ?_ (bad_bound h hq)
  rw [(runWithRandomPermutation_evalDistEq _).prEvent_eq (fun b => b = false),
    prEvent_bind_eq_sum_fintype,uniformPermutation]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton]
  rw [← Finset.mul_sum,prob,average,ENNReal.div_eq_inv_mul]
  exact mul_le_mul_right (Finset.sum_le_sum (fun π _ => fixed_bound a π)) _

theorem typed (h : Bounds p) : leanSphincs.Model.Correct (Rpm.scheme p) failure :=
  fun _ hq a _ => unrestricted h hq a

theorem typed_p61 : leanSphincs.Model.Correct (Rpm.scheme p61) failure :=
  typed bounds_p61

theorem typed_p62 : leanSphincs.Model.Correct (Rpm.scheme p62) failure :=
  typed bounds_p62

theorem typed_p63 : leanSphincs.Model.Correct (Rpm.scheme p63) failure :=
  typed bounds_p63

theorem typed_p64 : leanSphincs.Model.Correct (Rpm.scheme p64) failure :=
  typed bounds_p64

theorem typed_p65 : leanSphincs.Model.Correct (Rpm.scheme p65) failure :=
  typed bounds_p65

theorem typed_p67 : leanSphincs.Model.Correct (Rpm.scheme p67) failure :=
  typed bounds_p67

end Graft.Correct
end
end
