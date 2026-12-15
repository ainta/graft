module
public import Graft.Edges

@[expose] public section

/-!
# One complete guarded owner

The sum over guard endpoints, grouped by their attached depth, accounts
for exactly the guard digits. Combining it with all edge digits gives
the fixed weight of the decoded word.
-/

noncomputable section
namespace Graft
open Pos
open scoped Classical

variable {p : Profile} [Layout p]

def Profile.layerCalls (p : Profile) :=
  1 + p.L + (∑ j ∈ Finset.range p.L, p.bound j) + p.e

namespace Layer

variable (a : Challenge p) (l : Fin p.r) (s : Coord p → Label p)

abbrev here := Pos.start (i a) l.val (o a l)
abbrev next := suffix a l p.L

theorem zero : atDepth a l 0 = here a l := by
  simp only [atDepth,path,prefix_root,Profile.edge_zero]
  rfl

theorem next_some (hn : l.val+1 < p.r) :
    [here a ⟨l.val+1,hn⟩] = next a l := by
  have ho : o a ⟨l.val+1,hn⟩ = (choice a l).1.val := by simp [owner]
  simp only [next,suffix,descend,lt_self_iff_false,ite_false,ite_eq_left hn,
    path,prefix_last,here,ho]

theorem next_none (hn : ¬l.val+1 < p.r) : [] = next a l := by
  simp only [next,suffix,descend,lt_self_iff_false,ite_false,ite_eq_right hn]

theorem digits :
    (∑ j ∈ Finset.range p.L, digit p (choice a l) j) +
    (∑ d ∈ Finset.range (p.L+1), guardCost a l d) = p.e := by
  have maps : ∀ k ∈ Finset.range p.g, p.depth k ∈ Finset.range (p.L+1) :=
    fun k _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (p.depth_le k))
  unfold guardCost
  rw [Finset.sum_fiberwise_of_maps_to maps,← Finset.sum_range_add,Finset.sum_range]
  simp only [digit_fin,(choice a l).2.property]

def run (tail : Forest p (next a l)) : Frame p (here a l) :=
  Frame.relabel (zero a l)
    (ascend a l s p.L le_rfl (merge a l s p.L le_rfl tail))

theorem run_cost (tail : Forest p (next a l)) :
    (run a l s tail).cost = p.layerCalls + tail.cost := by
  rw [run,Frame.relabel_cost,ascend_cost,merge_cost,partialCost,Profile.layerCalls]
  have hd := digits a l
  rw [Finset.sum_range_succ] at hd
  omega

def Check (P : Test p) := ∀ k, P (request p a l k) (s k)

theorem check_iff (P : Test p) : Check a l s P ↔
    (∀ k : Fin p.L, CheckE a l s P k) ∧ (∀ k : Fin p.g, CheckG a l s P k) := by
  constructor
  · intro h
    constructor
    · intro k
      have he := h (coordE p k.val k.isLt)
      rw [reqE] at he
      exact he
    · intro k
      have he := h (coordG p k.val k.isLt)
      rw [reqG] at he
      exact he
  · rintro ⟨he,hg⟩ k
    by_cases hk : k.val < p.L
    · have e : k = coordE p k.val hk := Fin.ext rfl
      simpa only [CheckE,request,ite_eq_left hk] using he ⟨k.val,hk⟩
    · have hk' : k.val - p.L < p.g := by have := k.isLt; omega
      let j : Fin p.g := ⟨k.val-p.L,hk'⟩
      have e : k = coordG p j.val j.isLt := Fin.ext (Nat.add_sub_of_le (le_of_not_gt hk)).symm
      rw [e,reqG]
      exact hg j

theorem run_holds (tail : Forest p (next a l)) (P : Test p) :
    (run a l s tail).holds P ↔ Check a l s P ∧ tail.holds P := by
  rw [run,Frame.relabel_holds,ascend_holds,merge_holds,check_iff]
  constructor
  · rintro ⟨⟨hg,ht⟩,he,hg'⟩
    refine ⟨⟨fun k => he k k.isLt,fun k => ?_⟩,ht⟩
    rcases Nat.lt_or_eq_of_le (Layout.depths (p := p) k) with hk|hk
    · exact hg' k hk
    · exact hg k hk
  · rintro ⟨⟨he,hg⟩,ht⟩
    exact ⟨⟨fun k _ => hg k,ht⟩,fun k _ => he k,fun k _ => hg k⟩

end Layer
end Graft
end
end
