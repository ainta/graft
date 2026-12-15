module
public import Graft.TierBound
public import Graft.CheckedProfiles
public import Graft.TestedInputs
public import Graft.LevelConstants
public import Graft.LevelRunsP61
public import Graft.LevelRunsP62
public import Graft.LevelRunsP63
public import Graft.LevelRunsP64
public import Graft.LevelRunsP65
public import Graft.LevelRunsP67
@[expose] public section
/-! Concrete rates for the Automated population tiers. -/
noncomputable section
namespace Graft.Rpm
open leanSphincs.Model Lane Second Codec
open scoped Classical
set_option maxRecDepth 35000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1024

private theorem levels_p61 : CheckedTiers p61 92 52 uP61 vP61 := by
  let _ := Local.inhabited_word p61
  exact checked_tiers tested_p61 (by decide) first_p61_checked joint_p61_checked (by decide +kernel)

theorem single_p61 :
    StronglyUnforgeable (scheme p61) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 := by
  let _ := Local.inhabited_word p61
  apply automated_single (k := 24560799566373) (c := 775277765) parameters_p61
  · exact levels_p61.single (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p61]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p61_10 :
    StronglyUnforgeable (scheme p61) (2^10) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 155 := by
  let _ := Local.inhabited_word p61
  apply automated_many (k := 69390238651401121) (c := 2190348442258) parameters_p61 (by decide) (by decide)
  · exact levels_p61.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p61]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p61_20 :
    StronglyUnforgeable (scheme p61) (2^20) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 151 := by
  let _ := Local.inhabited_word p61
  apply automated_many (k := 2220487636849705679) (c := 70091150152403) parameters_p61 (by decide) (by decide)
  · exact levels_p61.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p61]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p61_30 :
    StronglyUnforgeable (scheme p61) (2^30) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 147 := by
  let _ := Local.inhabited_word p61
  apply automated_many (k := 71055604384177288185) (c := 2242916805034277) parameters_p61 (by decide) (by decide)
  · exact levels_p61.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p61]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p61_40 :
    StronglyUnforgeable (scheme p61) (2^40) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 144 := by
  let _ := Local.inhabited_word p61
  apply automated_many (k := 2273779345400060650185) (c := 71773337922283307) parameters_p61 (by decide) (by decide)
  · exact levels_p61.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p61]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

private theorem levels_p62 : CheckedTiers p62 72 29 uP62 vP62 := by
  let _ := Local.inhabited_word p62
  exact checked_tiers tested_p62 (by decide) first_p62_checked joint_p62_checked (by decide +kernel)

theorem single_p62 :
    StronglyUnforgeable (scheme p62) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 := by
  let _ := Local.inhabited_word p62
  apply automated_single (k := 662940127246) (c := 102305527) parameters_p62
  · exact levels_p62.single (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p62]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p62_10 :
    StronglyUnforgeable (scheme p62) (2^10) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 155 := by
  let _ := Local.inhabited_word p62
  apply automated_many (k := 12536090840328251) (c := 1934581003786) parameters_p62 (by decide) (by decide)
  · exact levels_p62.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p62]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p62_20 :
    StronglyUnforgeable (scheme p62) (2^20) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 151 := by
  let _ := Local.inhabited_word p62
  apply automated_many (k := 401205083099324119) (c := 61914335359582) parameters_p62 (by decide) (by decide)
  · exact levels_p62.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p62]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p62_30 :
    StronglyUnforgeable (scheme p62) (2^30) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 147 := by
  let _ := Local.inhabited_word p62
  apply automated_many (k := 12889943097010157746) (c := 1989187807664526) parameters_p62 (by decide) (by decide)
  · exact levels_p62.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p62]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p62_40 :
    StronglyUnforgeable (scheme p62) (2^40) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 144 := by
  let _ := Local.inhabited_word p62
  apply automated_many (k := 465091747444073851969) (c := 71773383830975311) parameters_p62 (by decide) (by decide)
  · exact levels_p62.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p62]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

private theorem levels_p63 : CheckedTiers p63 72 38 uP63 vP63 := by
  let _ := Local.inhabited_word p63
  exact checked_tiers tested_p63 (by decide) first_p63_checked joint_p63_checked (by decide +kernel)

theorem single_p63 :
    StronglyUnforgeable (scheme p63) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 := by
  let _ := Local.inhabited_word p63
  apply automated_single (k := 49599829547821) (c := 1583242772) parameters_p63
  · exact levels_p63.single (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p63]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p63_10 :
    StronglyUnforgeable (scheme p63) (2^10) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 155 := by
  let _ := Local.inhabited_word p63
  apply automated_many (k := 68604547915707872) (c := 2189879593803) parameters_p63 (by decide) (by decide)
  · exact levels_p63.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p63]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p63_20 :
    StronglyUnforgeable (scheme p63) (2^20) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 151 := by
  let _ := Local.inhabited_word p63
  apply automated_many (k := 2195345533307802126) (c := 70076147001855) parameters_p63 (by decide) (by decide)
  · exact levels_p63.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p63]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p63_30 :
    StronglyUnforgeable (scheme p63) (2^30) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 147 := by
  let _ := Local.inhabited_word p63
  apply automated_many (k := 70251057071123506824) (c := 2242436704227687) parameters_p63 (by decide) (by decide)
  · exact levels_p63.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p63]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p63_40 :
    StronglyUnforgeable (scheme p63) (2^40) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 144 := by
  let _ := Local.inhabited_word p63
  apply automated_many (k := 2248033831676363144959) (c := 71757974707668842) parameters_p63 (by decide) (by decide)
  · exact levels_p63.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p63]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

private theorem levels_p64 : CheckedTiers p64 58 25 uP64 vP64 := by
  let _ := Local.inhabited_word p64
  exact checked_tiers tested_p64 (by decide) first_p64_checked joint_p64_checked (by decide +kernel)

theorem single_p64 :
    StronglyUnforgeable (scheme p64) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 := by
  let _ := Local.inhabited_word p64
  apply automated_single (k := 557481604977484) (c := 32321521625) parameters_p64
  · exact levels_p64.single (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p64]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p64_10 :
    StronglyUnforgeable (scheme p64) (2^10) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 155 := by
  let _ := Local.inhabited_word p64
  apply automated_many (k := 37757262663181836) (c := 2189080627504) parameters_p64 (by decide) (by decide)
  · exact levels_p64.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p64]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p64_20 :
    StronglyUnforgeable (scheme p64) (2^20) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 151 := by
  let _ := Local.inhabited_word p64
  apply automated_many (k := 1208232417183744691) (c := 70050580773641) parameters_p64 (by decide) (by decide)
  · exact levels_p64.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p64]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p64_30 :
    StronglyUnforgeable (scheme p64) (2^30) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 147 := by
  let _ := Local.inhabited_word p64
  apply automated_many (k := 38663449598892002922) (c := 2241619294926485) parameters_p64 (by decide) (by decide)
  · exact levels_p64.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p64]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p64_40 :
    StronglyUnforgeable (scheme p64) (2^40) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 144 := by
  let _ := Local.inhabited_word p64
  apply automated_many (k := 1237242930153009075370) (c := 71732544651728263) parameters_p64 (by decide) (by decide)
  · exact levels_p64.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p64]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

private theorem levels_p65 : CheckedTiers p65 72 27 uP65 vP65 := by
  let _ := Local.inhabited_word p65
  exact checked_tiers tested_p65 (by decide) first_p65_checked joint_p65_checked (by decide +kernel)

theorem single_p65 :
    StronglyUnforgeable (scheme p65) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 := by
  let _ := Local.inhabited_word p65
  apply automated_single (k := 203037579220383) (c := 8867818799) parameters_p65
  · exact levels_p65.single (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p65]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p65_10 :
    StronglyUnforgeable (scheme p65) (2^10) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 155 := by
  let _ := Local.inhabited_word p65
  apply automated_many (k := 46716434610813776) (c := 2040375376084) parameters_p65 (by decide) (by decide)
  · exact levels_p65.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p65]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p65_20 :
    StronglyUnforgeable (scheme p65) (2^20) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 151 := by
  let _ := Local.inhabited_word p65
  apply automated_many (k := 1495029094607835168) (c := 65296518807121) parameters_p65 (by decide) (by decide)
  · exact levels_p65.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p65]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p65_30 :
    StronglyUnforgeable (scheme p65) (2^30) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 147 := by
  let _ := Local.inhabited_word p65
  apply automated_many (k := 47946594578728129106) (c := 2094103536806783) parameters_p65 (by decide) (by decide)
  · exact levels_p65.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p65]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p65_40 :
    StronglyUnforgeable (scheme p65) (2^40) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 144 := by
  let _ := Local.inhabited_word p65
  apply automated_many (k := 1642490503027361581920) (c := 71737006596233429) parameters_p65 (by decide) (by decide)
  · exact levels_p65.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p65]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

private theorem levels_p67 : CheckedTiers p67 72 44 uP67 vP67 := by
  let _ := Local.inhabited_word p67
  exact checked_tiers tested_p67 (by decide) first_p67_checked joint_p67_checked (by decide +kernel)

theorem single_p67 :
    StronglyUnforgeable (scheme p67) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 := by
  let _ := Local.inhabited_word p67
  apply automated_single (k := 581683063511917) (c := 66584599761) parameters_p67
  · exact levels_p67.single (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p67]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p67_10 :
    StronglyUnforgeable (scheme p67) (2^10) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 155 := by
  let _ := Local.inhabited_word p67
  apply automated_many (k := 19121456113619481) (c := 2188811368318) parameters_p67 (by decide) (by decide)
  · exact levels_p67.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p67]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p67_20 :
    StronglyUnforgeable (scheme p67) (2^20) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 151 := by
  let _ := Local.inhabited_word p67
  apply automated_many (k := 611886595635910198) (c := 70041963786162) parameters_p67 (by decide) (by decide)
  · exact levels_p67.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p67]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p67_30 :
    StronglyUnforgeable (scheme p67) (2^30) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 147 := by
  let _ := Local.inhabited_word p67
  apply automated_many (k := 19580371060438023466) (c := 2241342841167357) parameters_p67 (by decide) (by decide)
  · exact levels_p67.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p67]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

theorem many_p67_40 :
    StronglyUnforgeable (scheme p67) (2^40) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} 144 := by
  let _ := Local.inhabited_word p67
  apply automated_many (k := 626571874025047439917) (c := 71722970927775576) parameters_p67 (by decide) (by decide)
  · exact levels_p67.cover (by decide +kernel)
  · rw [challengeCopies,card_challenge,word_card_p67]; decide +kernel
  · rw [wotsCopies,card_digits]; decide +kernel

end Graft.Rpm
end
end
