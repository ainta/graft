module
public import Graft.Relay
public import Graft.VerifierPermutations
@[expose] public section

/-!
# Verification costs of the byte schemes
Each upper bound holds for arbitrary signatures and is attained when the verifier accepts.
-/
noncomputable section
namespace Graft.Wire
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
open scoped Classical

instance short_p61 : ShortInputs p61 := by constructor <;> decide +kernel

theorem cost_p61 : VerifiesWithin p61 (by decide) 644 := by
  have h : p61.permutations = 644 := by decide +kernel
  rw [← h]
  exact verified_cost

instance short_p62 : ShortInputs p62 := by constructor <;> decide +kernel

theorem cost_p62 : VerifiesWithin p62 (by decide) 575 := by
  have h : p62.permutations = 575 := by decide +kernel
  rw [← h]
  exact verified_cost

instance short_p63 : ShortInputs p63 := by constructor <;> decide +kernel

theorem cost_p63 : VerifiesWithin p63 (by decide) 490 := by
  have h : p63.permutations = 490 := by decide +kernel
  rw [← h]
  exact verified_cost

instance short_p64 : ShortInputs p64 := by constructor <;> decide +kernel

theorem cost_p64 : VerifiesWithin p64 (by decide) 326 := by
  have h : p64.permutations = 326 := by decide +kernel
  rw [← h]
  exact verified_cost

instance short_p65 : ShortInputs p65 := by constructor <;> decide +kernel

theorem cost_p65 : VerifiesWithin p65 (by decide) 336 := by
  have h : p65.permutations = 336 := by decide +kernel
  rw [← h]
  exact verified_cost

instance short_p67 : ShortInputs p67 := by constructor <;> decide +kernel

theorem cost_p67 : VerifiesWithin p67 (by decide) 399 := by
  have h : p67.permutations = 399 := by decide +kernel
  rw [← h]
  exact verified_cost

instance short_p68 : ShortInputs p68 := by constructor <;> decide +kernel

theorem cost_p68 : VerifiesWithin p68 (by decide) 399 := by
  have h : p68.permutations = 399 := by decide +kernel
  rw [← h]
  exact verified_cost

instance short_p71 : ShortInputs p71 := by constructor <;> decide +kernel

theorem cost_p71 : VerifiesWithin p71 (by decide) 636 := by
  have h : p71.permutations = 636 := by decide +kernel
  rw [← h]
  exact verified_cost

instance short_p72 : ShortInputs p72 := by constructor <;> decide +kernel

theorem cost_p72 : VerifiesWithin p72 (by decide) 567 := by
  have h : p72.permutations = 567 := by decide +kernel
  rw [← h]
  exact verified_cost

instance short_p77 : ShortInputs p77 := by constructor <;> decide +kernel

theorem cost_p77 : VerifiesWithin p77 (by decide) 391 := by
  have h : p77.permutations = 391 := by decide +kernel
  rw [← h]
  exact verified_cost

end Graft.Wire
end
end
