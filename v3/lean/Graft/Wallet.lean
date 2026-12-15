module
public import Graft.WalletTables
public import Graft.WalletLemmas
@[expose] public section

/-! Wallet instances in the Standard game. -/
noncomputable section
namespace Graft
open leanSphincs.Model ENNReal
open scoped Classical
set_option maxHeartbeats 10000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 1024

namespace Rpm
open Lane Second Codec
private theorem levels_p72 : Second.Standard.CheckedTiers p72 72 29 uP62 vP62 := by
  let _ := Local.inhabited_word p72
  exact Second.Standard.checked_tiers tested_p72 (by decide) first_p62_checked joint_p62_checked (by decide +kernel)

theorem single_p72 :
    StronglyUnforgeable (scheme p72) 1 [({.signTarget},130_687)]
      {.direct,.verifier} 159 := by
  let _ := Local.inhabited_word p72
  apply standard_single (k := 540404329127) (c := 112584234) parameters_p72
  · exact levels_p72.single (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p72]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p72_10 :
    StronglyUnforgeable (scheme p72) (2^10) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 154 := by
  let _ := Local.inhabited_word p72
  apply standard_many (k := 167626064681602812) (c := 34922096414977) parameters_p72 (by decide) (by decide)
  · exact levels_p72.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p72]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p72_20 :
    StronglyUnforgeable (scheme p72) (2^20) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 148 := by
  let _ := Local.inhabited_word p72
  apply standard_many (k := 5364067282984226133) (c := 1117514004690201) parameters_p72 (by decide) (by decide)
  · exact levels_p72.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p72]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p72_30 :
    StronglyUnforgeable (scheme p72) (2^30) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 144 := by
  let _ := Local.inhabited_word p72
  apply standard_many (k := 171684163344581866291) (c := 35767533626899586) parameters_p72 (by decide) (by decide)
  · exact levels_p72.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p72]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p72_40 :
    StronglyUnforgeable (scheme p72) (2^40) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 140 := by
  let _ := Local.inhabited_word p72
  apply standard_many (k := 5528719763051328888243) (c := 1151816604317473344) parameters_p72 (by decide) (by decide)
  · exact levels_p72.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p72]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

end Rpm

namespace Wire

theorem correct_p72 : leanSphincs.Model.Correct (scheme p72 (by decide))
    (fun q => (q:ℝ≥0∞)^2 / 2^436) :=
  correct _ _ _ _ _ Correct.typed_p72

theorem sizes_p72 : (key p72).size = 40 ∧ (signature p72).size = 3799 := by
  rw [key_size,signature_size]; decide +kernel

theorem single_p72 :
    StronglyUnforgeable (scheme p72 (by decide)) 1 [({.signTarget},130_687)]
      {.direct,.verifier} 159 :=
  security p72 (by decide) Rpm.single_p72

theorem many_p72_10 :
    StronglyUnforgeable (scheme p72 (by decide)) (2^10) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 154 :=
  security p72 (by decide) Rpm.many_p72_10

theorem many_p72_20 :
    StronglyUnforgeable (scheme p72 (by decide)) (2^20) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 148 :=
  security p72 (by decide) Rpm.many_p72_20

theorem many_p72_30 :
    StronglyUnforgeable (scheme p72 (by decide)) (2^30) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 144 :=
  security p72 (by decide) Rpm.many_p72_30

theorem many_p72_40 :
    StronglyUnforgeable (scheme p72 (by decide)) (2^40) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 140 :=
  security p72 (by decide) Rpm.many_p72_40

theorem all_p72 (d : ℕ) :
    StronglyUnforgeable (scheme p72 (by decide)) (2^d) [({.signTarget},130_687)]
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  all_calls _ single_p72 d

end Wire

namespace Current

theorem single_p72 :
    Dec14.StronglyUnforgeable (Wire.scheme p72 (by decide)) 1 130_687
      {.direct,.verifier} 159 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.single_p72)

theorem many_p72_10 :
    Dec14.StronglyUnforgeable (Wire.scheme p72 (by decide)) (2^10) 130_687
      {.direct,.sign,.verifier} 154 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p72_10)

theorem many_p72_20 :
    Dec14.StronglyUnforgeable (Wire.scheme p72 (by decide)) (2^20) 130_687
      {.direct,.sign,.verifier} 148 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p72_20)

theorem many_p72_30 :
    Dec14.StronglyUnforgeable (Wire.scheme p72 (by decide)) (2^30) 130_687
      {.direct,.sign,.verifier} 144 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p72_30)

theorem many_p72_40 :
    Dec14.StronglyUnforgeable (Wire.scheme p72 (by decide)) (2^40) 130_687
      {.direct,.sign,.verifier} 140 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p72_40)

theorem all_p72 (d : ℕ) :
    Dec14.StronglyUnforgeable (Wire.scheme p72 (by decide)) (2^d) 130_687
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  Dec14.of_singleton _ _ _ _ _ (Wire.all_p72 d)

end Current

namespace Rpm
open Lane Second Codec
private theorem levels_p77 : Second.Standard.CheckedTiers p77 72 44 uP67 vP67 := by
  let _ := Local.inhabited_word p77
  exact Second.Standard.checked_tiers tested_p77 (by decide) first_p67_checked joint_p67_checked (by decide +kernel)

theorem single_p77 :
    StronglyUnforgeable (scheme p77) 1 [({.signTarget},130_687)]
      {.direct,.verifier} 159 := by
  let _ := Local.inhabited_word p77
  apply standard_single (k := 522465116639310) (c := 89463204904) parameters_p77
  · exact levels_p77.single (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p77]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p77_10 :
    StronglyUnforgeable (scheme p77) (2^10) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 154 := by
  let _ := Local.inhabited_word p77
  apply standard_many (k := 65571977738800452) (c := 11228078379932) parameters_p77 (by decide) (by decide)
  · exact levels_p77.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p77]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p77_20 :
    StronglyUnforgeable (scheme p77) (2^20) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 148 := by
  let _ := Local.inhabited_word p77
  apply standard_many (k := 2098303287641642239) (c := 359298508157816) parameters_p77 (by decide) (by decide)
  · exact levels_p77.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p77]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p77_30 :
    StronglyUnforgeable (scheme p77) (2^30) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 144 := by
  let _ := Local.inhabited_word p77
  apply standard_many (k := 67145705204561008968) (c := 11497552261054968) parameters_p77 (by decide) (by decide)
  · exact levels_p77.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p77]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p77_40 :
    StronglyUnforgeable (scheme p77) (2^40) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 140 := by
  let _ := Local.inhabited_word p77
  apply standard_many (k := 2148662566575092585605) (c := 367921672358748731) parameters_p77 (by decide) (by decide)
  · exact levels_p77.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p77]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

end Rpm

namespace Wire

theorem correct_p77 : leanSphincs.Model.Correct (scheme p77 (by decide))
    (fun q => (q:ℝ≥0∞)^2 / 2^436) :=
  correct _ _ _ _ _ Correct.typed_p77

theorem sizes_p77 : (key p77).size = 40 ∧ (signature p77).size = 3819 := by
  rw [key_size,signature_size]; decide +kernel

theorem single_p77 :
    StronglyUnforgeable (scheme p77 (by decide)) 1 [({.signTarget},130_687)]
      {.direct,.verifier} 159 :=
  security p77 (by decide) Rpm.single_p77

theorem many_p77_10 :
    StronglyUnforgeable (scheme p77 (by decide)) (2^10) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 154 :=
  security p77 (by decide) Rpm.many_p77_10

theorem many_p77_20 :
    StronglyUnforgeable (scheme p77 (by decide)) (2^20) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 148 :=
  security p77 (by decide) Rpm.many_p77_20

theorem many_p77_30 :
    StronglyUnforgeable (scheme p77 (by decide)) (2^30) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 144 :=
  security p77 (by decide) Rpm.many_p77_30

theorem many_p77_40 :
    StronglyUnforgeable (scheme p77 (by decide)) (2^40) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 140 :=
  security p77 (by decide) Rpm.many_p77_40

theorem all_p77 (d : ℕ) :
    StronglyUnforgeable (scheme p77 (by decide)) (2^d) [({.signTarget},130_687)]
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  all_calls _ single_p77 d

end Wire

namespace Current

theorem single_p77 :
    Dec14.StronglyUnforgeable (Wire.scheme p77 (by decide)) 1 130_687
      {.direct,.verifier} 159 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.single_p77)

theorem many_p77_10 :
    Dec14.StronglyUnforgeable (Wire.scheme p77 (by decide)) (2^10) 130_687
      {.direct,.sign,.verifier} 154 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p77_10)

theorem many_p77_20 :
    Dec14.StronglyUnforgeable (Wire.scheme p77 (by decide)) (2^20) 130_687
      {.direct,.sign,.verifier} 148 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p77_20)

theorem many_p77_30 :
    Dec14.StronglyUnforgeable (Wire.scheme p77 (by decide)) (2^30) 130_687
      {.direct,.sign,.verifier} 144 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p77_30)

theorem many_p77_40 :
    Dec14.StronglyUnforgeable (Wire.scheme p77 (by decide)) (2^40) 130_687
      {.direct,.sign,.verifier} 140 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p77_40)

theorem all_p77 (d : ℕ) :
    Dec14.StronglyUnforgeable (Wire.scheme p77 (by decide)) (2^d) 130_687
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  Dec14.of_singleton _ _ _ _ _ (Wire.all_p77 d)

end Current

namespace Rpm
open Lane Second Codec
private theorem levels_p71 : Second.Standard.CheckedTiers p71 92 52 uP61 vP61 := by
  let _ := Local.inhabited_word p71
  exact Second.Standard.checked_tiers tested_p71 (by decide) first_p61_checked joint_p61_checked (by decide +kernel)

theorem single_p71 :
    StronglyUnforgeable (scheme p71) 1 [({.signTarget},130_687)]
      {.direct,.verifier} 159 := by
  let _ := Local.inhabited_word p71
  apply standard_single (k := 21199353932184) (c := 741443549) parameters_p71
  · exact levels_p71.single (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p71]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p71_10 :
    StronglyUnforgeable (scheme p71) (2^10) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 154 := by
  let _ := Local.inhabited_word p71
  apply standard_many (k := 1005597082678653840) (c := 35170575079691) parameters_p71 (by decide) (by decide)
  · exact levels_p71.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p71]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p71_20 :
    StronglyUnforgeable (scheme p71) (2^20) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 148 := by
  let _ := Local.inhabited_word p71
  apply standard_many (k := 32179106645718064402) (c := 1125458402550121) parameters_p71 (by decide) (by decide)
  · exact levels_p71.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p71]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p71_30 :
    StronglyUnforgeable (scheme p71) (2^30) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 144 := by
  let _ := Local.inhabited_word p71
  apply standard_many (k := 1029731412664146995136) (c := 36014668881644748) parameters_p71 (by decide) (by decide)
  · exact levels_p71.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p71]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p71_40 :
    StronglyUnforgeable (scheme p71) (2^40) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 140 := by
  let _ := Local.inhabited_word p71
  apply standard_many (k := 32951405206449692557561) (c := 1152469404254496386) parameters_p71 (by decide) (by decide)
  · exact levels_p71.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p71]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

end Rpm

namespace Wire

theorem correct_p71 : leanSphincs.Model.Correct (scheme p71 (by decide))
    (fun q => (q:ℝ≥0∞)^2 / 2^436) :=
  correct _ _ _ _ _ Correct.typed_p71

theorem sizes_p71 : (key p71).size = 40 ∧ (signature p71).size = 2928 := by
  rw [key_size,signature_size]; decide +kernel

theorem single_p71 :
    StronglyUnforgeable (scheme p71 (by decide)) 1 [({.signTarget},130_687)]
      {.direct,.verifier} 159 :=
  security p71 (by decide) Rpm.single_p71

theorem many_p71_10 :
    StronglyUnforgeable (scheme p71 (by decide)) (2^10) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 154 :=
  security p71 (by decide) Rpm.many_p71_10

theorem many_p71_20 :
    StronglyUnforgeable (scheme p71 (by decide)) (2^20) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 148 :=
  security p71 (by decide) Rpm.many_p71_20

theorem many_p71_30 :
    StronglyUnforgeable (scheme p71 (by decide)) (2^30) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 144 :=
  security p71 (by decide) Rpm.many_p71_30

theorem many_p71_40 :
    StronglyUnforgeable (scheme p71 (by decide)) (2^40) [({.signTarget},130_687)]
      {.direct,.sign,.verifier} 140 :=
  security p71 (by decide) Rpm.many_p71_40

theorem all_p71 (d : ℕ) :
    StronglyUnforgeable (scheme p71 (by decide)) (2^d) [({.signTarget},130_687)]
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  all_calls _ single_p71 d

end Wire

namespace Current

theorem single_p71 :
    Dec14.StronglyUnforgeable (Wire.scheme p71 (by decide)) 1 130_687
      {.direct,.verifier} 159 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.single_p71)

theorem many_p71_10 :
    Dec14.StronglyUnforgeable (Wire.scheme p71 (by decide)) (2^10) 130_687
      {.direct,.sign,.verifier} 154 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p71_10)

theorem many_p71_20 :
    Dec14.StronglyUnforgeable (Wire.scheme p71 (by decide)) (2^20) 130_687
      {.direct,.sign,.verifier} 148 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p71_20)

theorem many_p71_30 :
    Dec14.StronglyUnforgeable (Wire.scheme p71 (by decide)) (2^30) 130_687
      {.direct,.sign,.verifier} 144 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p71_30)

theorem many_p71_40 :
    Dec14.StronglyUnforgeable (Wire.scheme p71 (by decide)) (2^40) 130_687
      {.direct,.sign,.verifier} 140 :=
  Dec14.of_singleton _ _ _ _ _ (Wire.many_p71_40)

theorem all_p71 (d : ℕ) :
    Dec14.StronglyUnforgeable (Wire.scheme p71 (by decide)) (2^d) 130_687
      {.direct,.keygen,.signer,.verifier} (159-d) :=
  Dec14.of_singleton _ _ _ _ _ (Wire.all_p71 d)

end Current

end Graft
end
end
