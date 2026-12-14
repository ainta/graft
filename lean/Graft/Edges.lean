module
public import Graft.Guards

@[expose] public section

/-!
# Sibling edge openings and ascent in an owner

The selected child is evaluated through its full edge chain. Only the
digit of the selected word remains to be evaluated at the sibling.
The parity rule orders the two before the guarded merge.
-/

noncomputable section
namespace Graft
open Pos
open scoped Classical

variable {p : Profile} [Layout p]

namespace Forest
variable {x y : List Pos}
def relabel (h : x = y) (a : Forest p x) : Forest p y := h ▸ a

@[simp] theorem relabel_cost (h : x = y) (a : Forest p x) :
    (relabel h a).cost = a.cost := by subst y; rfl

@[simp] theorem relabel_holds (h : x = y) (a : Forest p x) (P : Test p) :
    (relabel h a).holds P ↔ a.holds P := by subst y; rfl

end Forest

namespace Layer

variable (a : Challenge p) (l : Fin p.r) (s : Coord p → Label p)

abbrev edge (d x : ℕ) := Pos.node (i a) l.val (o a l) (d+1) x

theorem links (d : ℕ) (hd : d < p.L) (x : ℕ) (hx : x < 2^(d+1)) :
    ∀ z < p.edge (d+1), Frame.Link p (edge a l d x z) (edge a l d x (z+1)) := by
  intro z hz
  exact ⟨⟨valid_owned p a l,hd,hx,hz.le⟩,by simp [Raw],by simp only [children,ite_eq_left hz]⟩

theorem suffix_eq (d : ℕ) (hd : d < p.L) :
    [edge a l d (path a l d * 2) 0, edge a l d (path a l d * 2 + 1) 0] = suffix a l d := by
  simp only [suffix,descend,ite_eq_left hd]

def branch (d : ℕ) (hd : d < p.L) (x : Frame p (atDepth a l (d+1))) :
    Forest p (suffix a l d) :=
  let z := path a l (d+1)
  let hz := prefix_lt p (choice a l).1 hd
  let v := Frame.walk (edge a l d z) (p.edge (d+1)) (links a l d hd z hz) x
  let w := Frame.walk (edge a l d (sibling z)) (digit p (choice a l) d)
    (fun j hj => links a l d hd _ (sibling_lt hz) j
      (hj.trans_le (by rw [Profile.edge_succ]; exact digit_le p _ _)))
    (Frame.point _ (s (coordE p d hd)))
  Forest.relabel (suffix_eq a l d hd)
    (Forest.ordered (fun u => edge a l d u 0) z (path a l d)
      (prefix_parent p (choice a l).1 hd) v w)

theorem branch_cost (d : ℕ) (hd : d < p.L) (x : Frame p (atDepth a l (d+1))) :
    (branch a l s d hd x).cost = x.cost + p.bound d + digit p (choice a l) d := by
  simp only [branch,Forest.relabel_cost,Forest.ordered_cost,Frame.walk_cost,Frame.point_cost,
    Nat.zero_add,Profile.edge_succ]

theorem branch_holds (d : ℕ) (hd : d < p.L) (x : Frame p (atDepth a l (d+1))) (P : Test p) :
    (branch a l s d hd x).holds P ↔ x.holds P ∧ CheckE a l s P ⟨d,hd⟩ := by
  simp only [branch,Forest.relabel_holds,Forest.ordered_holds,Frame.walk_holds,Frame.point_holds]
  rfl

def ascend : (d : ℕ) → d ≤ p.L → Frame p (atDepth a l d) → Frame p (atDepth a l 0)
  | 0,_,x => x
  | d+1,hd,x => ascend d (le_of_lt hd)
      (merge a l s d (le_of_lt hd) (branch a l s d hd x))

def partialCost (d : ℕ) :=
  d + (∑ j ∈ Finset.range d, p.bound j) + (∑ j ∈ Finset.range d, digit p (choice a l) j) +
    ∑ j ∈ Finset.range d, guardCost a l j

theorem ascend_cost (d : ℕ) (hd : d ≤ p.L) (x : Frame p (atDepth a l d)) :
    (ascend a l s d hd x).cost = x.cost + partialCost a l d := by
  induction d with
  | zero => simp [ascend,partialCost]
  | succ d ih =>
    rw [ascend,ih,merge_cost,branch_cost]
    simp only [partialCost,Finset.sum_range_succ]
    omega

theorem ascend_holds (d : ℕ) (hd : d ≤ p.L) (x : Frame p (atDepth a l d)) (P : Test p) :
    (ascend a l s d hd x).holds P ↔ x.holds P ∧
      (∀ k : Fin p.L, k.val < d → CheckE a l s P k) ∧
      (∀ k : Fin p.g, p.pos k < d → CheckG a l s P k) := by
  induction d with
  | zero => simp [ascend]
  | succ d ih =>
    rw [ascend,ih,merge_holds,branch_holds]
    constructor
    · rintro ⟨⟨hg,hx,he⟩,he',hg'⟩
      refine ⟨hx,?_,?_⟩
      · intro k hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|h
        · exact he' k h
        · exact (show k = ⟨d,hd⟩ from Fin.ext h).symm ▸ he
      · intro k hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|h
        · exact hg' k h
        · exact hg k h
    · rintro ⟨hx,he,hg⟩
      exact ⟨⟨fun k hk => hg k (by omega),hx,he ⟨d,hd⟩ (Nat.lt_succ_self _)⟩,
        fun k hk => he k (Nat.lt_succ_of_lt hk),
        fun k hk => hg k (Nat.lt_succ_of_lt hk)⟩

end Layer
end Graft
end
end
