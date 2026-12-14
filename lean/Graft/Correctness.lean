module
public import Graft.WireScheme
public import Graft.CorrectTyped

@[expose] public section

/-!
# GP3 byte-scheme correctness

Every adversary choosing the seed and 36-byte message after its forward
and inverse permutation queries has failure probability at most q² / 2⁴³⁶
for q ≥ 1. Rejection by the verifier and exhaustion of a counter are
both failures in this game.
-/

noncomputable section
namespace Graft.Wire
open ENNReal

theorem correct_v1 : leanSphincs.Model.Correct (scheme v1 (by decide))
    (fun q => (q:ℝ≥0∞)^2 / 2^436) :=
  correct _ _ _ _ _ Correct.typed_v1

theorem correct_short143 : leanSphincs.Model.Correct (scheme short143 (by decide))
    (fun q => (q:ℝ≥0∞)^2 / 2^436) :=
  correct _ _ _ _ _ Correct.typed_short143

theorem correct_steady : leanSphincs.Model.Correct (scheme steady (by decide))
    (fun q => (q:ℝ≥0∞)^2 / 2^436) :=
  correct _ _ _ _ _ Correct.typed_steady

theorem sizes_v1 : (key v1).size = 36 ∧ (signature v1).size = 2989 := by
  rw [key_size,signature_size]; decide +kernel

theorem sizes_short143 : (key short143).size = 36 ∧ (signature short143).size = 2460 := by
  rw [key_size,signature_size]; decide +kernel

theorem sizes_steady : (key steady).size = 36 ∧ (signature steady).size = 2989 := by
  rw [key_size,signature_size]; decide +kernel

end Graft.Wire
end
end
