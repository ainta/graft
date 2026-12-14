module

public import Proof.MultiUser.Cover.Covered
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# The few-time part of GRAFT

Every digest selects a graph and then a route in the graph.  The entries of
a route have independent slot and word coordinates under the uniform law.
Slot prefixes are numbered from the root, so that depth zero is the empty
prefix.  The source of an edge disclosure must be at the same graph, layer
and owner.  Reaching a sibling gives the full chain, following the target
branch gives only the digit disclosed by the other opening.  Guard chains
are shared exactly at the prefix to which they are attached.
-/

namespace Graft

structure Profile where
  h : ℕ  -- graph index bits, including the b levels below the one-time key
  b : ℕ
  u : ℕ  -- initial owner bits
  L : ℕ  -- slot bits
  r : ℕ  -- route length
  g : ℕ  -- number of guard coordinates
  e : ℕ  -- sum of the digits of a graph word
  cap : Fin (L + g) → ℕ
  pos : Fin g → ℕ
  z : ℕ  -- length of the one-time word
  T : ℕ  -- sum of its digits
  W : Fin z → ℕ
  grind : ℕ  -- denominator in the acceptance threshold for a message

  bits : ℕ := 130
  version : ℕ := 11

def short : Profile where
  h := 23
  b := 2
  u := 5
  L := 5
  r := 12
  g := 1
  e := 12
  cap i := [3,4,5,6,6,8][i.val]?.getD 0
  pos _ := 5
  z := 21
  T := 538
  W i := if i.val < 7 then 69 else 70
  grind := 36864

def swift : Profile where
  h := 21
  b := 0
  u := 4
  L := 5
  r := 15
  g := 1
  e := 7
  cap i := [1,2,2,3,3,5][i.val]?.getD 0
  pos _ := 5
  z := 31
  T := 191
  W _ := 17
  grind := 12288
  version := 9

def verifyProfile : Profile where
  h := 22
  b := 0
  u := 5
  L := 6
  r := 10
  g := 4
  e := 6
  cap i := [0,0,0,1,1,1,4,4,4,4][i.val]?.getD 0
  pos i := if i.val < 2 then 5 else 6
  z := 55
  T := 82
  W i := if i.val < 50 then 4 else 5
  grind := 20480
  version := 12

def strong : Profile where
  h := 23
  b := 2
  u := 5
  L := 5
  r := 14
  g := 1
  e := 10
  cap i := [3,4,4,4,5,7][i.val]?.getD 0
  pos _ := 5
  z := 36
  T := 193
  W i := if i.val < 33 then 15 else 16
  grind := 16384
  bits := 146
  version := 14

abbrev Slot (p : Profile) := Fin (2 ^ p.L)
abbrev Coord (p : Profile) := Fin (p.L + p.g)
abbrev Word (p : Profile) :=
  { w : (i : Coord p) → Fin (p.cap i + 1) // ∑ i, (w i).val = p.e }
abbrev WotsWord (p : Profile) :=
  { w : (i : Fin p.z) → Fin (p.W i + 1) // ∑ i, (w i).val = p.T }
abbrev Entry (p : Profile) := Slot p × Word p
abbrev Selection (p : Profile) := Fin (2 ^ p.u) × (Fin p.r → Entry p)
abbrev Challenge (p : Profile) := Fin (2 ^ p.h) × Selection p

/-- Integer indexing of the starting owner of each layer. -/
def owner (p : Profile) (s : Selection p) (i : Fin p.r) : ℕ :=
  if hi : i.val = 0 then s.1.val else
    (s.2 ⟨i.val - 1, by have := i.isLt; omega⟩).1.val

def slotPrefix (p : Profile) (x : Slot p) (d : ℕ) : ℕ :=
  x.val / 2 ^ (p.L - d)

/-- Which target digit an opening of this owner can supply. -/
def Supplies (p : Profile) (src target : Entry p) (i : Coord p) : Prop :=
  if hi : i.val < p.L then
    slotPrefix p src.1 i.val = slotPrefix p target.1 i.val ∧
    (slotPrefix p src.1 (i.val+1) ≠ slotPrefix p target.1 (i.val+1) ∨
      target.2.val i ≤ src.2.val i)
  else
    let d := p.pos ⟨i.val - p.L, by have := i.isLt; omega⟩
    slotPrefix p src.1 d = slotPrefix p target.1 d ∧ target.2.val i ≤ src.2.val i

/-- With a guard at full depth the exact-slot witness is necessary even for digit zero.
It is explicit here so that the statement also makes sense with zero edge coordinates. -/
def Covers (p : Profile) (opened : List (Selection p)) (selected : Selection p) : Prop :=
  ∀ l : Fin p.r,
    (∃ s ∈ opened, owner p s l = owner p selected l ∧ (s.2 l).1 = (selected.2 l).1) ∧
    (∀ i : Coord p, ∃ s ∈ opened, owner p s l = owner p selected l ∧
      Supplies p (s.2 l) (selected.2 l) i)

def Covered (p : Profile) (opened : List (Challenge p)) (target : Challenge p) : Prop :=
  Covers p (leanSphincs.MultiUser.Cover.openedAt opened target.1) target.2

theorem covers_mono (p : Profile) (xs ys : List (Selection p)) (s : Selection p)
    (h : xs ⊆ ys) (hx : Covers p xs s) : Covers p ys s := by
  intro l
  obtain ⟨⟨a, ha, ea⟩, g⟩ := hx l
  refine ⟨⟨a, h ha, ea⟩, ?_⟩
  intro i
  obtain ⟨b, hb, eb⟩ := g i
  exact ⟨b, h hb, eb⟩

theorem covers_nil (p : Profile) (hr : 0 < p.r) (s : Selection p) : ¬Covers p [] s := by
  intro h
  obtain ⟨a, ha, _⟩ := (h ⟨0,hr⟩).1
  simp at ha

noncomputable def maxCover (p : Profile) (users requests : ℕ) :=
  leanSphincs.MultiUser.Cover.coverMax (Covers p) p.h p.h users requests

end Graft

end
