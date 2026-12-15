module
public import Graft.FastGroup
@[expose] public section
/-!
# A single expansion per graph

Only valid owners and guard slots contribute. This proves the exact byte
count even when the first layer has a different number of owners.
-/
noncomputable section
namespace Graft
open Pos Expansion leanSphincs.Transfer
open scoped Classical

def Profile.guardSeeds (p : Profile) :=
  (∑ l : Fin p.r, p.owners l.val) * (∑ k : Fin p.g, 2^(p.depth k.val))

def Profile.guardCalls (p : Profile) := 1 + (p.guardSeeds*p.width-1)/136

namespace Fast
variable {p : Profile} [Layout p]

def boxes (p : Profile) [Layout p] :
    {v : GuardBox p // ok p v} ≃
    (Σ l : Fin p.r, Fin (p.owners l.val)) × (Σ k : Fin p.g, Bits (p.depth k.val)) where
  toFun v := (⟨v.val.1,⟨v.val.2.1.val,v.property.1⟩⟩,
      ⟨v.val.2.2.1,⟨v.val.2.2.2.val,v.property.2⟩⟩)
  invFun v := ⟨(v.1.1,⟨v.1.2.val,v.1.2.isLt.trans_le (p.owners_le _)⟩,v.2.1,
      ⟨v.2.2.val,v.2.2.isLt.trans_le (Nat.pow_le_pow_right (by decide) (p.depth_le _))⟩),
      v.1.2.isLt,v.2.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem blocks_exact (p : Profile) [Layout p] : (blocks p).length = p.guardSeeds := by
  rw [blocks,List.length_mergeSort,List.length_map,Finset.length_toList,
    ← Fintype.card_subtype, Fintype.card_congr (boxes p)]
  simp only [Profile.guardSeeds,Fintype.card_prod,Fintype.card_sigma,Bits,Fintype.card_fin]

variable (H : Table p) (s : Seed) (t : DomainTag) (i : LeafIndex p)

def pick (f : Bits p.b → Answer) : Labels p := fun v =>
  if hv : Valid p v ∧ Raw p v then
    let z : Origin p := ⟨v,hv⟩
    match (Origin.locate z).1 with
    | .inl u => (Origin.cell z).get (f (within p u.val))
    | .inr _ => 0
  else 0

def expand : Algo p (Labels p) :=
  pick <$> collect (2^p.b) (fun j => ask (.guards t (index i j) s))

theorem expand_eval (L : Labels p) (h : Resolved s t H L)
    {v : Pos} (hv : Valid p v) (hr : Raw p v) (hb : bucket p v = some i.val) :
    eval H (expand s t i) v = L v := by
  rw [expand,eval_map,collect_eval,pick,dite_eq_left (And.intro hv hr)]
  let z : Origin p := ⟨v,hv,hr⟩
  have hloc : ∃ u : GraphIndex p, (Origin.locate z).1 = .inl u ∧ u.val/2^p.b = i.val := by
    cases v with
    | guard x l o k y a => exact ⟨⟨x,hv.1.1⟩,rfl,Option.some.inj hb⟩
    | chain x k a => simp [bucket] at hb
    | _ => simp [Raw] at hr
  obtain ⟨u,hu,ho⟩ := hloc
  have hi : index i (within p u.val) = u := Fin.ext (own_index i ho)
  have he := (Origin.cell_view z s t (H (Batch.query s t (Origin.locate z).1))).trans (h.source z)
  simp only [hu,Batch.query] at he
  dsimp only
  erw [hu]
  dsimp only
  rw [hi,eval_ask]
  exact he

theorem guards_weight (u : GraphIndex p) :
    Rpm.weight (Input.guards t u s) = p.guardCalls := by
  simp only [Rpm.weight,Input.bytes,List.length_append,Address.header_length,Input.body,
    Bytes.pack_length,Input.read,Input.usesX,Profile.guardCalls,blocks_exact]
  rfl

theorem expand_charge : charge H (expand s t i) = 2^p.b * p.guardCalls := by
  rw [expand,charge_map]
  exact collect_charge _ _ _ _ fun j => (charge_ask _ _).trans (guards_weight s t _)

end Fast
end Graft
end
end

