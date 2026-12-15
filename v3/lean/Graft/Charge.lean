module
public import Graft.VerifyCost
public import Graft.WireScheme
@[expose] public section
/-!
# The byte verifier over the public permutation

This is the verifier clause of the upstream CostsAtMost definition plus
equality on acceptance. All inputs are covered, including invalid keys,
incorrect lengths, unused bits and both challenge rejections.
-/
noncomputable section
namespace Graft
open leanSphincs.Transfer leanSphincs.Model OracleComp OracleSpec
open scoped Classical
variable {p : Profile} [Layout p] [ShortInputs p] {X : Type}
  {goal : Labels p → X} {avail : (Pos → Prop) → Prop}

theorem sum_weight (xs : List (Input p)) :
    (xs.map Rpm.weight).sum = xs.length + (xs.map overrun).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    have := Rpm.positive x
    unfold overrun
    omega

theorem Circuit.charge (c : Circuit p X goal avail) (t : DomainTag) (H : Table p) :
    ((traceH H (c.run t)).map Rpm.weight).sum = c.cost + c.extra t H := by
  rw [sum_weight,c.traced]
  rfl

theorem weight_trial (pk : PublicKey p) (m : Subject p) (s : Salt) (c : Counter) :
    Rpm.weight (Input.trial pk m s c) = 1 := by
  have he : p.eth := ShortInputs.eth
  simp only [Rpm.weight,Input.bytes,List.length_append,Address.header_length,Input.body,
    Bytes.pack_length,Bytes.label_length,ShortInputs.width,Input.usesX]
  simp [Profile.msgBytes,he]

theorem weight_encode (t : DomainTag) (i : LeafIndex p) (x : Label p) (c : Counter) :
    Rpm.weight (Input.encode t i x c) = 1 := by
  simp only [Rpm.weight,Input.bytes,List.length_append,Address.header_length,Input.body,
    Bytes.pack_length,Bytes.label_length,ShortInputs.width,Input.usesX]
  rfl

variable (H : Table p) (pk : PublicKey p) (s : Signature p)

theorem subject_fixed (msg : Tx p) : traceH H (subject msg) = [] := by
  cases msg with
  | fixed => simp [subject]
  | raw hn => exact (hn ShortInputs.eth).elim

theorem charge_upper (a : Challenge p) (u : Option (WotsWord p)) :
    ((traceH H (checkUpper pk s a u)).map Rpm.weight).sum ≤ p.topCalls + p.extraBlocks p.z := by
  cases u with
  | none => simp [checkUpper]
  | some w => rw [checkUpper,traceH_map,Circuit.charge,s.above_cost,s.above_extra]

theorem charge_lower (u : Option (Challenge p)) :
    ((traceH H (checkLower pk s u)).map Rpm.weight).sum ≤
      p.bottomCalls + (1 + (p.topCalls + p.extraBlocks p.z)) := by
  cases u with
  | none => simp [checkLower]
  | some a =>
    rw [checkLower,traceH_bind,traceH_query_bind,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,Circuit.charge,s.below_cost,s.below_extra,Nat.add_zero,
      weight_encode]
    exact Nat.add_le_add_left (Nat.add_le_add_left (charge_upper H pk s a _) _) _

theorem verify_charge (msg : Tx p) :
    ((traceH H (verify pk msg s)).map Rpm.weight).sum ≤ p.permutations := by
  rw [verify,traceH_bind,subject_fixed,List.nil_append,checkSubject,traceH_query_bind,
    List.map_cons,List.sum_cons,weight_trial]
  refine (Nat.add_le_add_left (charge_lower H pk s _) _).trans_eq ?_
  rw [Profile.permutations,Profile.verifyCalls,Profile.preCalls,ite_eq_left ShortInputs.eth]
  omega

theorem exact_charge (msg : Tx p) (ok : eval H (verify pk msg s) = true) :
    ((traceH H (verify pk msg s)).map Rpm.weight).sum = p.permutations := by
  obtain ⟨a,w,_,_,_,h⟩ := verify_success pk s H msg ok
  rw [h,subject_fixed,List.nil_append,List.map_cons,List.sum_cons,weight_trial,
    List.map_append,List.sum_append,List.map_cons,List.sum_cons,weight_encode,
    Circuit.charge,s.below_cost,s.below_extra,Circuit.charge,s.above_cost,s.above_extra,
    Profile.permutations,Profile.verifyCalls,Profile.preCalls,ite_eq_left ShortInputs.eth]
  omega

end Graft
end
end
