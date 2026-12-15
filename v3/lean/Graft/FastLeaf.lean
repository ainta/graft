module
public import Graft.Charge
public import Graft.Transfer
@[expose] public section

/-!
# Upper-tree leaves with one SHAKE expansion per leaf

Every leaf shares the same seed expansion across its WOTS chains. The
verification frame combinators also express the full key-generation chains.
The interpretation and the cost are proved for each fixed hash table.
-/
noncomputable section
namespace Graft
open leanSphincs.Transfer
open scoped Classical

def charge {p : Profile} [Layout p] {X : Type} (H : Table p) (a : Algo p X) :=
  ((traceH H a).map Rpm.weight).sum

variable {p : Profile} [Layout p] {X Y : Type} (H : Table p)

@[simp] theorem charge_pure (x : X) : charge H (pure x) = 0 := by
  simp [charge]
@[simp] theorem charge_ask (q : Input p) : charge H (ask q) = Rpm.weight q := by
  simp [charge]
@[simp] theorem charge_map (f : X → Y) (x : Algo p X) : charge H (f <$> x) = charge H x := by
  simp only [charge,traceH_map]
theorem charge_bind (a : Algo p X) (f : X → Algo p Y) :
    charge H (a >>= f) = charge H a + charge H (f (eval H a)) := by
  simp only [charge,traceH_bind,List.map_append,List.sum_append]

def Profile.seedBlocks (p : Profile) := 1 + (p.z*p.width-1)/136
def Profile.chainCalls (p : Profile) := ((List.range p.z).map p.wmax).sum
def Profile.leafCalls (p : Profile) := p.seedBlocks + (p.chainCalls + 1 + p.extraBlocks p.z)

namespace Fast
open Pos Expansion

variable (s : Seed) (t : DomainTag) (i : LeafIndex p)

def source (k : ℕ) (hk : k ∈ List.range p.z) : Origin p :=
  ⟨.chain i.val k (p.wmax k),⟨i.isLt,List.mem_range.mp hk,le_rfl⟩,rfl⟩

def startPoint (x : Answer) (k : ℕ) (hk : k ∈ List.range p.z) : Frame p (.chain i.val k 0) :=
  Frame.walk (Pos.chain i.val k) (p.wmax k)
    (fun j hj =>
      ⟨⟨i.isLt,List.mem_range.mp hk,hj.le⟩,Nat.ne_of_lt hj,by simp only [children,ite_eq_left hj]⟩)
    (Frame.point _ ((Origin.cell (source i k hk)).get x))

def leafFrame (x : Answer) : Frame p (.leaf i.val) :=
  Frame.make _ i.isLt (by simp [Raw])
    (Forest.row (fun k => .chain i.val k 0) (List.range p.z)
      (startPoint i x) Forest.nil) (by simp [children])

def leaf : Algo p (Label p) := do
  let x ← ask (.wots t i s)
  (leafFrame i x).run t

theorem start_honest (L : Labels p) (h : Resolved s t H L) (k : ℕ) (hk : k ∈ List.range p.z) :
    (startPoint i (eval H (ask (.wots t i s))) k hk).holds (honest L) := by
  erw [startPoint,Frame.walk_holds,Frame.point_holds,eval_ask]
  let v := source i k hk
  exact (Origin.cell_view v s t (H (.wots t i s))).trans (h.source v)

theorem leaf_eval (L : Labels p) (h : Resolved s t H L) :
    eval H (leaf s t i) = L (.leaf i.val) := by
  rw [leaf,eval_bind]
  apply Circuit.complete _ t L H h.prescribed
  erw [leafFrame,Frame.make_holds,Forest.row_holds]
  exact ⟨start_honest H s t i L h, by simp⟩

theorem wots_charge : Rpm.weight (Input.wots t i s) = p.seedBlocks := by
  simp only [Rpm.weight,Input.bytes,List.length_append,Address.header_length,Input.body,
    Bytes.pack_length,Input.read,Input.usesX,Profile.seedBlocks]
  rfl

variable [ShortInputs p]
theorem start_cost (x : Answer) (k : ℕ) (hk : k ∈ List.range p.z) :
    (startPoint i x k hk).cost = p.wmax k := by erw [startPoint,Frame.walk_cost,Frame.point_cost,Nat.zero_add]

theorem start_extra (x : Answer) (k : ℕ) (hk : k ∈ List.range p.z) :
    (startPoint i x k hk).extra t H = 0 := by
  erw [startPoint,Frame.walk_extra,Frame.point_extra]

theorem leafFrame_charge (x : Answer) :
    charge H ((leafFrame i x).run t) = p.chainCalls + 1 + p.extraBlocks p.z := by
  unfold charge
  rw [Circuit.charge]
  erw [leafFrame,Frame.make_cost,Forest.row_cost _ _ _ _ _ (start_cost i x),
    Frame.make_extra,Forest.row_extra t H _ _ _ _ (start_extra H t i x),
    Forest.nil_extra]
  simp [Profile.chainCalls]

theorem leaf_charge : charge H (leaf s t i) = p.leafCalls := by
  rw [leaf,charge_bind,charge_ask,wots_charge,leafFrame_charge]
  rfl

end Fast
end Graft
end
end
