module
public import Graft.Merkle

@[expose] public section

/-!
# Verifying one-time signatures

The digits record steps remaining. The sum of the accepted vector is
exactly the cost of completing all its chains.
-/

noncomputable section
namespace Graft
open Pos
open scoped Classical

variable {p : Profile} [Layout p]

namespace Frame

variable (a : Challenge p) (w : WotsWord p) (s : Fin p.z → Label p)

def wotsPoint (k : ℕ) (hk : k ∈ List.range p.z) : Frame p (.chain (group p a) k 0) :=
  let hk' := List.mem_range.mp hk
  walk (Pos.chain (group p a) k) (wd p w k)
    (fun j hj => by
      have hu := lt_of_lt_of_le hj (wd_le p w k)
      exact ⟨⟨group_lt p a,hk',hu.le⟩,Nat.ne_of_lt hu,by simp only [children,ite_eq_left hu]⟩)
    (point _ (s ⟨k,hk'⟩))

theorem wotsPoint_cost (k : ℕ) (hk : k ∈ List.range p.z) :
    (wotsPoint a w s k hk).cost = wd p w k := by
  simp [wotsPoint]

theorem wotsPoint_holds (k : ℕ) (hk : k ∈ List.range p.z) (P : Test p) :
    (wotsPoint a w s k hk).holds P ↔
      P (wotsAt p (group p a) w ⟨k,List.mem_range.mp hk⟩) (s ⟨k,List.mem_range.mp hk⟩) := by
  rw [wotsPoint,walk_holds,point_holds,wotsAt,wd,dite_eq_left (List.mem_range.mp hk)]

def wotsLeaf : Frame p (.leaf (group p a)) :=
  make _ (group_lt p a) (by simp [Raw])
    (Forest.row (fun k => .chain (group p a) k 0) (List.range p.z)
      (wotsPoint a w s) Forest.nil) (by simp [children])

@[simp] theorem wotsLeaf_cost : (wotsLeaf a w s).cost = p.T + 1 := by
  erw [wotsLeaf,make_cost,Forest.row_cost _ _ _ _ _ (wotsPoint_cost a w s)]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_range]
  simp only [wd_fin,Forest.nil_cost,Nat.add_zero,w.property]

@[simp] theorem wotsLeaf_holds (P : Test p) :
    (wotsLeaf a w s).holds P ↔ ∀ k, P (wotsAt p (group p a) w k) (s k) := by
  erw [wotsLeaf,make_holds,Forest.row_holds]
  simp only [wotsPoint_holds,Forest.nil_holds,and_true]
  exact ⟨fun h k => h k.val (List.mem_range.mpr k.isLt),fun h _ _ => h _⟩

end Frame
end Graft
end
end
