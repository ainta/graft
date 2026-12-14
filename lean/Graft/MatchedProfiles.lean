module

public import Graft.Count

@[expose] public section

/-! Candidate parameters with the Automated signing quota. -/

namespace Graft

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def v1 : Profile where
  h := 23
  b := 1
  u := 5
  L := 6
  r := 10
  g := 3
  e := 6
  cap i := [0, 1, 1, 1, 1, 1, 4, 4, 4][i.val]?.getD 0
  pos i := [6, 6, 6][i.val]?.getD 0
  z := 44
  T := 126
  W i := if i.val < 14 then 8 else 9
  grind := 106496
  bits := 146
  version := 15

theorem word_card_v1 : Fintype.card (Word v1) = 392 := by
  rw [word_card v1 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_v1 :
    Fintype.card (WotsWord v1) = 907324469580453798962455169928563692485 := by
  rw [wots_card v1 (2^160) (by decide +kernel)]
  decide +kernel

def v2 : Profile where
  h := 22
  b := 0
  u := 7
  L := 6
  r := 10
  g := 3
  e := 6
  cap i := [0, 1, 1, 1, 1, 1, 4, 4, 4][i.val]?.getD 0
  pos i := [6, 6, 6][i.val]?.getD 0
  z := 43
  T := 130
  W i := if i.val < 34 then 9 else 10
  grind := 122880
  bits := 146
  version := 16

theorem word_card_v2 : Fintype.card (Word v2) = 392 := by
  rw [word_card v2 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_v2 :
    Fintype.card (WotsWord v2) = 856385019264583380029446353239976687564 := by
  rw [wots_card v2 (2^160) (by decide +kernel)]
  decide +kernel

def short143 : Profile where
  h := 24
  b := 3
  u := 3
  L := 5
  r := 13
  g := 1
  e := 7
  cap i := [2, 2, 3, 3, 3, 5][i.val]?.getD 0
  pos i := [5][i.val]?.getD 0
  z := 28
  T := 309
  W i := if i.val < 18 then 34 else 35
  grind := 100352
  bits := 146
  version := 17

theorem word_card_short143 : Fintype.card (Word short143) = 378 := by
  rw [word_card short143 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_short143 :
    Fintype.card (WotsWord short143) = 962288571293893781359931232986698089280 := by
  rw [wots_card short143 (2^160) (by decide +kernel)]
  decide +kernel

def swift143 : Profile where
  h := 22
  b := 0
  u := 3
  L := 5
  r := 16
  g := 1
  e := 5
  cap i := [1, 2, 2, 2, 2, 3][i.val]?.getD 0
  pos i := [5][i.val]?.getD 0
  z := 41
  T := 153
  W i := if i.val < 23 then 10 else 11
  grind := 7168
  bits := 146
  version := 18

theorem word_card_swift143 : Fintype.card (Word swift143) = 110 := by
  rw [word_card swift143 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_swift143 :
    Fintype.card (WotsWord swift143) = 6661419285713575601684233547683254887894 := by
  rw [wots_card swift143 (2^160) (by decide +kernel)]
  decide +kernel

def v3 : Profile where
  h := 22
  b := 0
  u := 6
  L := 6
  r := 11
  g := 2
  e := 5
  cap i := [1, 1, 1, 1, 1, 1, 4, 4][i.val]?.getD 0
  pos i := [5, 6][i.val]?.getD 0
  z := 46
  T := 114
  W i := if i.val < 10 then 7 else 8
  grind := 143360
  bits := 146
  version := 19

theorem word_card_v3 : Fintype.card (Word v3) = 190 := by
  rw [word_card v3 (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_v3 :
    Fintype.card (WotsWord v3) = 354383123689404402353726338993087154576 := by
  rw [wots_card v3 (2^160) (by decide +kernel)]
  decide +kernel

def steady : Profile where
  h := 22
  b := 0
  u := 5
  L := 5
  r := 16
  g := 1
  e := 5
  cap i := [1, 2, 2, 2, 2, 3][i.val]?.getD 0
  pos i := [5][i.val]?.getD 0
  z := 39
  T := 182
  W i := if i.val < 2 then 11 else 12
  grind := 544
  bits := 146
  version := 20

theorem word_card_steady : Fintype.card (Word steady) = 110 := by
  rw [word_card steady (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_steady :
    Fintype.card (WotsWord steady) = 36936015283392915536034508074143943341505 := by
  rw [wots_card steady (2^160) (by decide +kernel)]
  decide +kernel

end Graft

end
