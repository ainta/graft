module
public import Graft.FastRows
@[expose] public section

/-!
# WOTS opening work

The verifier consumes exactly T steps. The signer consumes the complement,
independently of the particular admissible word.
-/
noncomputable section
namespace Graft
open Pos Expansion leanSphincs.Transfer
open scoped Classical

def Profile.openCalls (p : Profile) := p.seedBlocks + (p.chainCalls-p.T)

namespace Fast
variable {p : Profile} [Layout p]
variable (H : Table p) (s : Seed) (t : DomainTag) (i : LeafIndex p)
    (w : WotsWord p) (x : Answer) (k : Fin p.z)

theorem digit_le : (w.val k).val ≤ p.wmax k.val := by
  rw [Profile.wmax_fin]
  exact Nat.le_of_lt_succ (w.val k).isLt

def openChain : Frame p (wotsAt p i.val w k) :=
  Frame.walk (fun j => .chain i.val k.val ((w.val k).val+j))
    (p.wmax k.val-(w.val k).val)
    (fun j hj => by
      have hd : (w.val k).val+j < p.wmax k.val := by omega
      exact ⟨⟨i.isLt,k.isLt,hd.le⟩,Nat.ne_of_lt hd,by simp only [children,ite_eq_left hd,Nat.add_assoc]⟩)
    (Frame.point _ ((Origin.cell (source i k.val (List.mem_range.mpr k.isLt))).get x))

def chains : Algo p (Fin p.z → Label p) := do
  let y ← ask (.wots t i s)
  collect p.z fun j => (openChain i w y j).run t

theorem chain_eval (L : Labels p) (h : Resolved s t H L) :
    eval H ((openChain i w (eval H (ask (.wots t i s))) k).run t) = L (wotsAt p i.val w k) := by
  apply Circuit.complete _ t L H h.prescribed
  erw [openChain,Frame.walk_holds,Frame.point_holds,eval_ask,Nat.add_sub_of_le (digit_le w k)]
  let z := source i k.val (List.mem_range.mpr k.isLt)
  exact (Origin.cell_view z s t (H (.wots t i s))).trans (h.source z)

theorem chains_eval (L : Labels p) (h : Resolved s t H L) :
    eval H (chains s t i w) = fun j => L (wotsAt p i.val w j) := by
  rw [chains,eval_bind,collect_eval]
  exact funext fun j => chain_eval H s t i w j L h

variable [ShortInputs p]
theorem chain_charge :
    charge H ((openChain i w x k).run t) = p.wmax k.val - (w.val k).val := by
  unfold charge
  rw [Circuit.charge]
  erw [openChain,Frame.walk_cost,Frame.point_cost,Frame.walk_extra,Frame.point_extra]
  simp

theorem chain_total :
    ∑ j : Fin p.z, (p.wmax j.val - (w.val j).val) = p.chainCalls - p.T := by
  have he : (∑ j : Fin p.z, (p.wmax j.val - (w.val j).val)) + p.T = p.chainCalls := by
    rw [Profile.chainCalls,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
      Finset.sum_range]
    conv => lhs; rhs; rw [← w.property]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (digit_le w j)
  rw [← he,Nat.add_sub_cancel]

theorem chains_charge : charge H (chains s t i w) = p.openCalls := by
  rw [chains,charge_bind,charge_ask,wots_charge,charge_all,Profile.openCalls]
  simp only [chain_charge,chain_total]

end Fast
end Graft
end
end

