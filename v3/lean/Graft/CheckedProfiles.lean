module
public import Graft.Constants
public import Graft.Layouts

@[expose] public section

/-! Kernel-checked parameter inequalities for the Ethereum profiles. -/

namespace Graft.Rpm

set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

theorem parameters_p61 : Parameters p61 := by
  refine ⟨by decide, rfl, sites_p61, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · rw [wots_card_p61]; decide
  · rw [card_digits]; decide +kernel
  · rw [word_card_p61]; decide

theorem parameters_p62 : Parameters p62 := by
  refine ⟨by decide, rfl, sites_p62, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · rw [wots_card_p62]; decide
  · rw [card_digits]; decide +kernel
  · rw [word_card_p62]; decide

theorem parameters_p63 : Parameters p63 := by
  refine ⟨by decide, rfl, sites_p63, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · rw [wots_card_p63]; decide
  · rw [card_digits]; decide +kernel
  · rw [word_card_p63]; decide

theorem parameters_p64 : Parameters p64 := by
  refine ⟨by decide, rfl, sites_p64, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · rw [wots_card_p64]; decide
  · rw [card_digits]; decide +kernel
  · rw [word_card_p64]; decide

theorem parameters_p65 : Parameters p65 := by
  refine ⟨by decide, rfl, sites_p65, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · rw [wots_card_p65]; decide
  · rw [card_digits]; decide +kernel
  · rw [word_card_p65]; decide

theorem parameters_p67 : Parameters p67 := by
  refine ⟨by decide, rfl, sites_p67, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · rw [wots_card_p67]; decide
  · rw [card_digits]; decide +kernel
  · rw [word_card_p67]; decide

end Graft.Rpm
end
