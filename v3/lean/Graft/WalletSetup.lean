module
public import Graft.Current
public import Graft.WalletLemmas
@[expose] public section

/-! Wallet instances in the Standard game. -/
noncomputable section
namespace Graft
open leanSphincs.Model ENNReal
open scoped Classical
set_option maxHeartbeats 24000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 1024

def p72 : Profile := { p62 with h := 15, grind := 4800, version := 72 }

instance layout_p72 : Layout p72 := by constructor <;> decide +kernel

theorem sites_p72 : sites p72 ≤ 2^46 := by decide +kernel

theorem word_card_p72 : Fintype.card (Word p72) = 20 := by
  rw [word_card p72 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_p72 : Fintype.card (WotsWord p72) = 788437399383210356145675548591718127062539139 := by
  rw [wots_card p72 (2^164) (by decide +kernel)]
  decide +kernel

namespace Rpm

theorem parameters_p72 : Parameters p72 := by
  refine ⟨by decide, rfl, sites_p72, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · rw [wots_card_p72]; decide
  · rw [card_digits]; decide +kernel
  · rw [word_card_p72]; decide

end Rpm

namespace Correct

theorem bounds_p72 : Bounds p72 := by
  refine ⟨Rpm.parameters_p72,?_,?_⟩
  · rw [challengeCopies,card_challenge,word_card_p72]; decide +kernel
  · rw [wotsCopies,card_digits,wots_card_p72]; decide +kernel

theorem typed_p72 : leanSphincs.Model.Correct (Rpm.scheme p72) failure :=
  typed bounds_p72

end Correct

namespace Local
instance small_p72 : SmallGrid p72 where
  guard := by decide +kernel
  box := by decide +kernel
  total := by rw [← List.sum_ofFn]; decide +kernel
  weight := by decide +kernel
  words := by decide +kernel
  fits := by decide +kernel

end Local

def p77 : Profile := { p67 with h := 15, grind := 5840, version := 77 }

instance layout_p77 : Layout p77 := by constructor <;> decide +kernel

theorem sites_p77 : sites p77 ≤ 2^46 := by decide +kernel

theorem word_card_p77 : Fintype.card (Word p77) = 11 := by
  rw [word_card p77 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_p77 : Fintype.card (WotsWord p77) = 248633387054106353918776866978962070569794936 := by
  rw [wots_card p77 (2^164) (by decide +kernel)]
  decide +kernel

namespace Rpm

theorem parameters_p77 : Parameters p77 := by
  refine ⟨by decide, rfl, sites_p77, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · rw [wots_card_p77]; decide
  · rw [card_digits]; decide +kernel
  · rw [word_card_p77]; decide

end Rpm

namespace Correct

theorem bounds_p77 : Bounds p77 := by
  refine ⟨Rpm.parameters_p77,?_,?_⟩
  · rw [challengeCopies,card_challenge,word_card_p77]; decide +kernel
  · rw [wotsCopies,card_digits,wots_card_p77]; decide +kernel

theorem typed_p77 : leanSphincs.Model.Correct (Rpm.scheme p77) failure :=
  typed bounds_p77

end Correct

namespace Local
instance small_p77 : SmallGrid p77 where
  guard := by decide +kernel
  box := by decide +kernel
  total := by rw [← List.sum_ofFn]; decide +kernel
  weight := by decide +kernel
  words := by decide +kernel
  fits := by decide +kernel

end Local

def p71 : Profile := { p61 with h := 14, grind := 28592, version := 71 }

instance layout_p71 : Layout p71 := by constructor <;> decide +kernel

theorem sites_p71 : sites p71 ≤ 2^46 := by decide +kernel

theorem word_card_p71 : Fintype.card (Word p71) = 236 := by
  rw [word_card p71 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_p71 : Fintype.card (WotsWord p71) = 79067767193972890046763367960068309327591815 := by
  rw [wots_card p71 (2^164) (by decide +kernel)]
  decide +kernel

namespace Rpm

theorem parameters_p71 : Parameters p71 := by
  refine ⟨by decide, rfl, sites_p71, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · rw [wots_card_p71]; decide
  · rw [card_digits]; decide +kernel
  · rw [word_card_p71]; decide

end Rpm

namespace Correct

theorem bounds_p71 : Bounds p71 := by
  refine ⟨Rpm.parameters_p71,?_,?_⟩
  · rw [challengeCopies,card_challenge,word_card_p71]; decide +kernel
  · rw [wotsCopies,card_digits,wots_card_p71]; decide +kernel

theorem typed_p71 : leanSphincs.Model.Correct (Rpm.scheme p71) failure :=
  typed bounds_p71

end Correct

namespace Local
instance small_p71 : SmallGrid p71 where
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
