module
public import Graft.Route
public import Graft.Wots
public import Graft.Disclosure

@[expose] public section

/-!
# The signed fields and the two verification subcircuits

The supplied labels are split into the route, owner path, lower path,
one-time chains and upper path, in that wire order. The salt and the two
counters form the initial 32 bytes.
-/

noncomputable section
namespace Graft
open Pos
open scoped Classical

@[ext] structure Signature (p : Profile) where
  salt : Salt
  counter : Counter
  wcounter : Counter
  openings : Openings p
  owners : Fin p.u → Label p
  bottom : Fin p.b → Label p
  chains : Fin p.z → Label p
  top : Fin p.a → Label p
  deriving Fintype

variable {p : Profile} [Layout p]

def Profile.bottomCalls (p : Profile) := p.r * p.layerCalls + p.u + p.b
def Profile.topCalls (p : Profile) := p.T + 1 + p.a

def leafIndex (a : Challenge p) : LeafIndex p := ⟨group p a,group_lt p a⟩

def signFields (L : Labels p) (r : Salt) (c : Counter) (a : Challenge p) (j : Counter)
    (w : WotsWord p) : Signature p where
  salt := r
  counter := c
  wcounter := j
  openings l k := L (request p a l k)
  owners h := L (ownerPath p a h)
  bottom h := L (bottomPath p a h)
  chains k := L (wotsAt p (group p a) w k)
  top h := L (upperPath p a h)

namespace Signature

variable (σ : Signature p) (a : Challenge p) (w : WotsWord p)

def below : Frame p (encoded p (group p a)) :=
  Frame.lowerTree a σ.bottom (Frame.owners a σ.owners (Frame.route a σ.openings))

def above : Frame p (root p) :=
  Frame.upperTree a σ.top (Frame.wotsLeaf a w σ.chains)

@[simp] theorem below_cost : (σ.below a).cost = p.bottomCalls := by
  simp [below,Profile.bottomCalls]
@[simp] theorem above_cost : (σ.above a w).cost = p.topCalls := by
  simp [above,Profile.topCalls]

theorem below_holds (P : Test p) : (σ.below a).holds P ↔
    ((∀ l k, P (request p a l k) (σ.openings l k)) ∧
     (∀ h, P (ownerPath p a h) (σ.owners h))) ∧
    (∀ h, P (bottomPath p a h) (σ.bottom h)) := by
  simp only [below,Frame.lowerTree_holds,Frame.owners_holds,Frame.route_holds]

theorem above_holds (P : Test p) : (σ.above a w).holds P ↔
    (∀ k, P (wotsAt p (group p a) w k) (σ.chains k)) ∧
    (∀ h, P (upperPath p a h) (σ.top h)) := by
  simp only [above,Frame.upperTree_holds,Frame.wotsLeaf_holds]

theorem below_honest (L : Labels p) (r : Salt) (c j : Counter) :
    ((signFields L r c a j w).below a).holds (honest L) := by
  rw [below_holds]
  exact ⟨⟨fun _ _ => rfl,fun _ => rfl⟩,fun _ => rfl⟩

theorem above_honest (L : Labels p) (r : Salt) (c j : Counter) :
    ((signFields L r c a j w).above a w).holds (honest L) := by
  rw [above_holds]
  exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem signed_of_known {L : Labels p} {A : Pos → Prop}
    (hb : (σ.below a).holds (known L A)) (ht : (σ.above a w).holds (known L A)) :
    σ = signFields L σ.salt σ.counter a σ.wcounter w := by
  obtain ⟨⟨hr,ho⟩,hd⟩ := (σ.below_holds a _).mp hb
  obtain ⟨hw,hp⟩ := (σ.above_holds a w _).mp ht
  exact Signature.ext rfl rfl rfl
    (funext fun l => funext fun k => (hr l k).1) (funext fun h => (ho h).1)
    (funext fun h => (hd h).1) (funext fun k => (hw k).1) (funext fun h => (hp h).1)

theorem covered_of_known {L : Labels p} {H : History p} {v : Codes p}
    (hb : (σ.below a).holds (known L (Visible p H v))) : Covered p H a := by
  have hr := ((σ.below_holds a _).mp hb).1.1
  exact covered_of_visible (w := v) fun l k => (hr l k).2

theorem wots_of_known {L : Labels p} {H : History p} {v : Codes p}
    (ht : (σ.above a w).holds (known L (Visible p H v))) :
    (∃ b ∈ H, group p b = group p a) ∧ v (group p a) = some w := by
  have hw := ((σ.above_holds a w _).mp ht).1
  exact wots_of_visible fun k => (hw k).2

end Signature
end Graft
end
end
