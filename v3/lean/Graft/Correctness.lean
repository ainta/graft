module
public import Graft.WireScheme
public import Graft.CorrectTyped

@[expose] public section

/-!
# GP5 byte-scheme correctness

Every adversary choosing the seed and 40-byte message after its forward
and inverse permutation queries has failure probability at most q² / 2⁴³⁶
for q ≥ 1. Rejection by the verifier and exhaustion of a counter are
both failures in this game.
-/

noncomputable section
namespace Graft.Wire
open ENNReal

theorem correct_p61 : leanSphincs.Model.Correct (scheme p61 (by decide))
    (fun q => (q:ℝ≥0∞)^2 / 2^436) :=
  correct _ _ _ _ _ Correct.typed_p61

theorem correct_p62 : leanSphincs.Model.Correct (scheme p62 (by decide))
    (fun q => (q:ℝ≥0∞)^2 / 2^436) :=
  correct _ _ _ _ _ Correct.typed_p62

theorem correct_p63 : leanSphincs.Model.Correct (scheme p63 (by decide))
    (fun q => (q:ℝ≥0∞)^2 / 2^436) :=
  correct _ _ _ _ _ Correct.typed_p63

theorem correct_p64 : leanSphincs.Model.Correct (scheme p64 (by decide))
    (fun q => (q:ℝ≥0∞)^2 / 2^436) :=
  correct _ _ _ _ _ Correct.typed_p64

theorem correct_p65 : leanSphincs.Model.Correct (scheme p65 (by decide))
    (fun q => (q:ℝ≥0∞)^2 / 2^436) :=
  correct _ _ _ _ _ Correct.typed_p65

theorem correct_p67 : leanSphincs.Model.Correct (scheme p67 (by decide))
    (fun q => (q:ℝ≥0∞)^2 / 2^436) :=
  correct _ _ _ _ _ Correct.typed_p67

theorem sizes_p61 : (key p61).size = 40 ∧ (signature p61).size = 3090 := by
  rw [key_size,signature_size]; decide +kernel

theorem sizes_p62 : (key p62).size = 40 ∧ (signature p62).size = 3961 := by
  rw [key_size,signature_size]; decide +kernel

theorem sizes_p63 : (key p63).size = 40 ∧ (signature p63).size = 3495 := by
  rw [key_size,signature_size]; decide +kernel

theorem sizes_p64 : (key p64).size = 40 ∧ (signature p64).size = 4467 := by
  rw [key_size,signature_size]; decide +kernel

theorem sizes_p65 : (key p65).size = 40 ∧ (signature p65).size = 4649 := by
  rw [key_size,signature_size]; decide +kernel

theorem sizes_p67 : (key p67).size = 40 ∧ (signature p67).size = 3981 := by
  rw [key_size,signature_size]; decide +kernel

end Graft.Wire
end
end
