module
public import Graft.Layer
public import Graft.Merkle

@[expose] public section

/-!
# Following the selected route through shared owners

The next layer takes its owner from the full slot of the previous
layer. This is the only successor at full depth. The final layer ends
with its terminal guards.
-/

noncomputable section
namespace Graft
open Pos
open scoped Classical

variable {p : Profile} [Layout p]

abbrev Openings (p : Profile) := Fin p.r → Coord p → Label p

namespace Layer

variable (a : Challenge p) (s : Openings p)

def stack (l : Fin p.r) : Frame p (here a l) :=
  run a l (s l)
    (if hn : l.val+1 < p.r then
       Forest.relabel (next_some a l hn)
         (Forest.cons (stack ⟨l.val+1,hn⟩) Forest.nil)
     else Forest.relabel (next_none a l hn) Forest.nil)
termination_by p.r - l.val
decreasing_by omega

theorem stack_cost (l : Fin p.r) :
    (stack a s l).cost = (p.r - l.val) * p.layerCalls := by
  rw [stack,run_cost]
  split
  · rename_i hn
    rw [Forest.relabel_cost,Forest.cons_cost,Forest.nil_cost,stack_cost ⟨l.val+1,hn⟩]
    dsimp only
    rw [show p.r - l.val = (p.r - (l.val+1))+1 by omega, Nat.succ_mul]
    omega
  · rw [Forest.relabel_cost,Forest.nil_cost,show p.r - l.val = 1 by have := l.isLt; omega]
    simp
termination_by p.r - l.val
decreasing_by omega

theorem stack_holds (l : Fin p.r) (P : Test p) :
    (stack a s l).holds P ↔ ∀ j : Fin p.r, l.val ≤ j.val → Check a j (s j) P := by
  rw [stack,run_holds]
  split
  · rename_i hn
    rw [Forest.relabel_holds,Forest.cons_holds,stack_holds ⟨l.val+1,hn⟩]
    constructor
    · rintro ⟨hl,ht,_⟩ j hj
      rcases Nat.eq_or_lt_of_le hj with he|he
      · exact (Fin.ext he : l = j) ▸ hl
      · exact ht j he
    · intro h
      exact ⟨h l le_rfl,fun j hj => h j (le_of_lt hj),trivial⟩
  · rename_i hn
    rw [Forest.relabel_holds]
    constructor
    · rintro ⟨hl,_⟩ j hj
      have he : l = j := Fin.ext (by have := j.isLt; omega)
      exact he ▸ hl
    · intro h
      exact ⟨h l le_rfl,trivial⟩
termination_by p.r - l.val
decreasing_by omega

end Layer

namespace Frame

variable (a : Challenge p) (s : Openings p)

def route : Frame p (first a) :=
  Layer.stack a s ⟨0,Layout.layers⟩

@[simp] theorem route_cost : (route a s).cost = p.r * p.layerCalls := by
  exact Layer.stack_cost a s ⟨0,Layout.layers⟩

@[simp] theorem route_holds (P : Test p) :
    (route a s).holds P ↔ ∀ l k, P (request p a l k) (s l k) := by
  exact (Layer.stack_holds a s ⟨0,Layout.layers⟩ P).trans
    ⟨fun h l => h l (Nat.zero_le _),fun h l _ => h l⟩

end Frame
end Graft
end
end
