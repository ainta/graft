module
public import Graft.Combinators

@[expose] public section

/-!
# Guarded merging in a selected owner

The payload is the guard endpoints at this prefix followed by the two
ordered child endpoints. At full depth the suffix consists of the next
owner root or is empty.
-/

noncomputable section
namespace Graft
open Pos
open scoped Classical

variable {p : Profile} [Layout p]

namespace Layer

variable (a : Challenge p) (l : Fin p.r) (s : Coord p → Label p)

abbrev i := a.1.val
abbrev o := owner p a.2 l
abbrev choice := a.2.2 l
abbrev path (d : ℕ) := slotPrefix p (choice a l).1 d
abbrev atDepth (d : ℕ) := Pos.node (i a) l.val (o a l) d (path a l d) (p.edge d)
abbrev suffix (d : ℕ) := Pos.descend p (i a) l.val (o a l) d (path a l d)

def guardList (p : Profile) (d : ℕ) :=
  (List.range p.g).filter (fun k => p.depth k = d)

theorem guard_mem {d k : ℕ} : k ∈ guardList p d ↔ k < p.g ∧ p.depth k = d := by
  simp [guardList]

abbrev coordG (p : Profile) (k : ℕ) (hk : k < p.g) : Coord p :=
  ⟨p.L+k,Nat.add_lt_add_left hk _⟩

abbrev coordE (p : Profile) (k : ℕ) (hk : k < p.L) : Coord p :=
  ⟨k,by omega⟩

theorem reqG (k : ℕ) (hk : k < p.g) :
    request p a l (coordG p k hk) = guardAt p a l k := by
  simp [request]

theorem reqE (k : ℕ) (hk : k < p.L) :
    request p a l (coordE p k hk) = edgeAt p a l k := by
  simp [request,hk]

def guardPoint (d k : ℕ) (hk : k ∈ guardList p d) :
    Frame p (.guard (i a) l.val (o a l) k (path a l d) 0) :=
  let hm := guard_mem.mp hk
  Frame.walk (Pos.guard (i a) l.val (o a l) k (path a l d))
    (digit p (choice a l) (p.L+k))
    (fun j hj => by
      have hu : j < p.guard k := lt_of_lt_of_le hj (digit_le p (choice a l) (p.L+k))
      have hx : path a l d < 2^(p.depth k) := by
        rw [← hm.2]
        exact prefix_lt p _ (p.depth_le _)
      exact ⟨⟨valid_owned p a l,hm.1,hx,hu.le⟩,Nat.ne_of_lt hu,by simp [children,hu]⟩)
    (Frame.point _ (s (coordG p k hm.1)))

theorem guardPoint_cost (d k : ℕ) (hk : k ∈ guardList p d) :
    (guardPoint a l s d k hk).cost = digit p (choice a l) (p.L+k) := by
  simp [guardPoint]

theorem guardPoint_holds (d k : ℕ) (hk : k ∈ guardList p d) (P : Test p) :
    (guardPoint a l s d k hk).holds P ↔
      P (guardAt p a l k) (s (coordG p k (guard_mem.mp hk).1)) := by
  simp only [guardPoint,Frame.walk_holds,Frame.point_holds,guardAt,(guard_mem.mp hk).2]

def merge (d : ℕ) (hd : d ≤ p.L) (tail : Forest p (suffix a l d)) : Frame p (atDepth a l d) :=
  Frame.make (atDepth a l d) ⟨valid_owned p a l,hd,prefix_lt p _ hd,le_rfl⟩
    (by simp [Raw])
    (Forest.row (fun k => .guard (i a) l.val (o a l) k (path a l d) 0)
      (guardList p d) (guardPoint a l s d) tail)
    (by simp only [children,lt_self_iff_false,ite_false]; rfl)

def guardCost (d : ℕ) :=
  ∑ k ∈ Finset.range p.g with p.depth k = d, digit p (choice a l) (p.L+k)

theorem merge_cost (d : ℕ) (hd : d ≤ p.L) (tail : Forest p (suffix a l d)) :
    (merge a l s d hd tail).cost = guardCost a l d + tail.cost + 1 := by
  erw [merge,Frame.make_cost,Forest.row_cost _ _ _ _ _ (guardPoint_cost a l s d)]
  rw [guardList,← List.sum_toFinset _ (List.Nodup.filter _ List.nodup_range)]
  simp only [List.toFinset_filter,List.toFinset_range,decide_eq_true_eq,guardCost]

def CheckG (P : Test p) (k : Fin p.g) :=
  P (guardAt p a l k.val) (s (coordG p k.val k.isLt))

def CheckE (P : Test p) (k : Fin p.L) :=
  P (edgeAt p a l k.val) (s (coordE p k.val k.isLt))

theorem merge_holds (d : ℕ) (hd : d ≤ p.L) (tail : Forest p (suffix a l d)) (P : Test p) :
    (merge a l s d hd tail).holds P ↔
    (∀ k : Fin p.g, p.pos k = d → CheckG a l s P k) ∧ tail.holds P := by
  erw [merge,Frame.make_holds,Forest.row_holds]
  simp only [guardPoint_holds]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h k hk
    exact h k.val (guard_mem.mpr ⟨k.isLt,by rw [Profile.depth_fin,hk]⟩)
  · intro h k hk
    obtain ⟨hk',hd'⟩ := guard_mem.mp hk
    exact h ⟨k,hk'⟩ (by rw [← Profile.depth_fin]; exact hd')

end Layer
end Graft
end
end
