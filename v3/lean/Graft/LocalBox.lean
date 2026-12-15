module
public import Graft.LocalNumbers
public import Graft.Paths

@[expose] public section

/-!
# Local word counts on the three terminal-guard profiles

The cap grid has fewer than 4096 points. We extract coefficients in
base 2^24, also sufficient for pairs of words. Separating the two
degree indices by a stride of 32 prevents overlap between rows.
-/

namespace Graft.Local

open PathMean
open scoped Classical

class Terminal (p : Profile) : Prop where
  guard : ∀ i, p.pos i = p.L
  box : boxSize p.cap < 2^12
  total : (∑ i, p.cap i) < 32
  weight : p.e < 32
  words : 0 < n p

abbrev Box (p : Profile) := (i : Coord p) → Fin (p.cap i + 1)

def degrees {p : Profile} (m : Box p) (i : Coord p) : ℕ := (m i).val

def trim {p : Profile} (d : ℕ) (m : Box p) : Box p :=
  fun i => if i.val < d then m i else Fin.last (p.cap i)

def count {p : Profile} (m : Box p) : ℕ := wordCount (degrees m) p.e (2^24)

variable {p : Profile}

theorem degrees_le (m : Box p) (i : Coord p) : degrees m i ≤ p.cap i :=
  Nat.le_of_lt_succ (m i).isLt

theorem card_box (p : Profile) : Fintype.card (Box p) = boxSize p.cap := by
  simp only [boxSize,Box,Fintype.card_pi,Fintype.card_fin,List.prod_ofFn]

theorem box_le (m : Box p) : boxSize (degrees m) ≤ boxSize p.cap := by
  simp only [boxSize,List.prod_ofFn]
  exact Finset.prod_le_prod (fun i _ => Nat.succ_le_succ (degrees_le m i))

abbrev Under (m : Box p) := {w : Word p // w.val ≤ m}

def underEquiv (m : Box p) : Under m ≃
    {w : (i : Coord p) → Fin (degrees m i + 1) // ∑ i, (w i).val = p.e} where
  toFun w := ⟨fun i => ⟨(w.val.val i).val,Nat.lt_succ_of_le (w.property i)⟩, w.val.property⟩
  invFun w := ⟨⟨fun i => ⟨(w.val i).val,Nat.lt_succ_of_le
      ((Nat.le_of_lt_succ (w.val i).isLt).trans (degrees_le m i))⟩,w.property⟩,
    fun i => Nat.le_of_lt_succ (w.val i).isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Terminal p]

theorem small (p : Profile) [Terminal p] : boxSize p.cap < 2^24 :=
  Terminal.box.trans (by decide)

theorem card_under (m : Box p) : Fintype.card (Under m) = count m :=
  (Fintype.card_congr (underEquiv m)).trans
    (box_word_card _ _ _ ((box_le m).trans_lt (small p)))

theorem card_word (p : Profile) [Terminal p] : Fintype.card (Word p) = n p :=
  word_card p _ (small p)

theorem card_entry (p : Profile) [Terminal p] :
    Fintype.card (Entry p) = 2^p.L * n p := by
  rw [Fintype.card_prod,card_word,Fintype.card_fin]

theorem inhabited_word (p : Profile) [Terminal p] : Nonempty (Word p) :=
  Fintype.card_pos_iff.mp ((card_word p).symm ▸ Terminal.words)

end Graft.Local
end
