module

public import Graft.Count

@[expose] public section

/-! Candidate parameters with the Automated signing quota. -/

namespace Graft

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def p61 : Profile where
  h := 22
  b := 0
  u := 5
  L := 6
  r := 13
  g := 1
  e := 5
  cap i := [1, 2, 2, 2, 2, 2, 3][i.val]?.getD 0
  pos i := [6][i.val]?.getD 0
  z := 33
  T := 310
  W i := if i.val < 17 then 27 else 28
  grind := 31680
  bits := 162
  version := 61

theorem word_card_p61 : Fintype.card (Word p61) = 236 := by
  rw [word_card p61 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_p61 :
    Fintype.card (WotsWord p61) = 79067767193972890046763367960068309327591815 := by
  rw [wots_card p61 (2^164) (by decide +kernel)]
  decide +kernel

def p62 : Profile where
  h := 23
  b := 0
  u := 5
  L := 4
  r := 24
  g := 1
  e := 4
  cap i := [0, 1, 2, 3, 4][i.val]?.getD 0
  pos i := [4][i.val]?.getD 0
  z := 46
  T := 177
  W i := if i.val < 43 then 10 else 11
  grind := 6480
  bits := 162
  version := 62

theorem word_card_p62 : Fintype.card (Word p62) = 20 := by
  rw [word_card p62 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_p62 :
    Fintype.card (WotsWord p62) = 788437399383210356145675548591718127062539139 := by
  rw [wots_card p62 (2^164) (by decide +kernel)]
  decide +kernel

def p63 : Profile where
  h := 23
  b := 0
  u := 6
  L := 5
  r := 16
  g := 1
  e := 4
  cap i := [1, 1, 2, 2, 2, 3][i.val]?.getD 0
  pos i := [5][i.val]?.getD 0
  z := 46
  T := 163
  W i := if i.val < 43 then 10 else 11
  grind := 31328
  bits := 162
  version := 63

theorem word_card_p63 : Fintype.card (Word p63) = 66 := by
  rw [word_card p63 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_p63 :
    Fintype.card (WotsWord p63) = 118688801834948265657185924496634772543768742 := by
  rw [wots_card p63 (2^164) (by decide +kernel)]
  decide +kernel

def p64 : Profile where
  h := 24
  b := 1
  u := 5
  L := 4
  r := 18
  g := 3
  e := 4
  cap i := [0, 0, 0, 1, 4, 4, 4][i.val]?.getD 0
  pos i := [4, 4, 4][i.val]?.getD 0
  z := 64
  T := 104
  W i := if i.val < 22 then 4 else 5
  grind := 17248
  bits := 162
  version := 64

theorem word_card_p64 : Fintype.card (Word p64) = 25 := by
  rw [word_card p64 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_p64 :
    Fintype.card (WotsWord p64) = 75641321484670156475561453130867732221352660 := by
  rw [wots_card p64 (2^164) (by decide +kernel)]
  decide +kernel

def p65 : Profile where
  h := 23
  b := 0
  u := 5
  L := 4
  r := 19
  g := 3
  e := 4
  cap i := [0, 0, 0, 1, 4, 4, 4][i.val]?.getD 0
  pos i := [4, 4, 4][i.val]?.getD 0
  z := 67
  T := 105
  W i := if i.val < 51 then 4 else 5
  grind := 22896
  bits := 162
  version := 65

theorem word_card_p65 : Fintype.card (Word p65) = 25 := by
  rw [word_card p65 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_p65 :
    Fintype.card (WotsWord p65) = 399076018851099271256334539509598940749550120 := by
  rw [wots_card p65 (2^164) (by decide +kernel)]
  decide +kernel

def p67 : Profile where
  h := 23
  b := 0
  u := 4
  L := 5
  r := 19
  g := 1
  e := 2
  cap i := [0, 1, 1, 1, 1, 2][i.val]?.getD 0
  pos i := [5][i.val]?.getD 0
  z := 54
  T := 133
  W i := if i.val < 13 then 6 else 7
  grind := 8736
  bits := 162
  version := 67

theorem word_card_p67 : Fintype.card (Word p67) = 11 := by
  rw [word_card p67 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_p67 :
    Fintype.card (WotsWord p67) = 248633387054106353918776866978962070569794936 := by
  rw [wots_card p67 (2^164) (by decide +kernel)]
  decide +kernel

end Graft
end
