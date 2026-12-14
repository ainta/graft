module
public import Graft.Constants
public import Graft.Layouts

@[expose] public section

/-! Kernel-checked parameter inequalities for the Ethereum profiles. -/

namespace Graft.Rpm

set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

theorem parameters_v1 : Parameters v1 := by
  refine ⟨by decide, rfl, sites_v1, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · rw [wots_card_v1]; decide
  · rw [card_digits]; decide +kernel
  · rw [word_card_v1]; decide

theorem parameters_short143 : Parameters short143 := by
  refine ⟨by decide, rfl, sites_short143, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · rw [wots_card_short143]; decide
  · rw [card_digits]; decide +kernel
  · rw [word_card_short143]; decide

theorem parameters_steady : Parameters steady := by
  refine ⟨by decide, rfl, sites_steady, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · rw [wots_card_steady]; decide
  · rw [card_digits]; decide +kernel
  · rw [word_card_steady]; decide

end Graft.Rpm
end
