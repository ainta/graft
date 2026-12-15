module
public import Graft.Wallet
public import Graft.WalletLemmas
@[expose] public section

/-! The Relay profile groups two graphs under one upper leaf. -/
noncomputable section
namespace Graft
open leanSphincs.Model ENNReal
open scoped Classical
set_option maxHeartbeats 24000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 1024

def p68 : Profile := { p67 with b := 1, version := 68 }

instance layout_p68 : Layout p68 := by constructor <;> decide +kernel

theorem sites_p68 : sites p68 ≤ 2^46 := by decide +kernel

theorem word_card_p68 : Fintype.card (Word p68) = 11 := by
  rw [word_card p68 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_p68 : Fintype.card (WotsWord p68) = 248633387054106353918776866978962070569794936 := by
  rw [wots_card p68 (2^164) (by decide +kernel)]
  decide +kernel

namespace Rpm

theorem parameters_p68 : Parameters p68 := by
  refine ⟨by decide, rfl, sites_p68, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · rw [wots_card_p68]; decide
  · rw [card_digits]; decide +kernel
  · rw [word_card_p68]; decide

end Rpm

namespace Correct

theorem bounds_p68 : Bounds p68 := by
  refine ⟨Rpm.parameters_p68,?_,?_⟩
  · rw [challengeCopies,card_challenge,word_card_p68]; decide +kernel
  · rw [wotsCopies,card_digits,wots_card_p68]; decide +kernel

theorem typed_p68 : leanSphincs.Model.Correct (Rpm.scheme p68) failure :=
  typed bounds_p68

end Correct

namespace Local
instance small_p68 : SmallGrid p68 where
  guard := by decide +kernel
  box := by decide +kernel
  total := by rw [← List.sum_ofFn]; decide +kernel
  weight := by decide +kernel
  words := by decide +kernel
  fits := by decide +kernel

end Local

end Graft
end
end
