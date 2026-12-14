module
public import Graft.Signature
public import Graft.Subject

@[expose] public section

/-!
# The verifier

The search counters in a claimed signature are unrestricted. Each is
checked by a single trial. An accepting run has the full typed query
count and exposes a trace containing both exact calls and the ordered
calls of the two verification subcircuits.
-/

noncomputable section
namespace Graft
open Expansion Pos leanSphincs.Transfer
open scoped Classical

variable {p : Profile} [Layout p]

def Profile.verifyCalls (p : Profile) :=
  p.preCalls + (1 + (p.bottomCalls + (1 + p.topCalls)))

variable (pk : PublicKey p) (m : Subject p) (σ : Signature p)

def checkUpper (a : Challenge p) (r : Option (WotsWord p)) : Algo p Bool :=
  match r with
  | none => pure false
  | some w => (fun y => decide (y = pk.2)) <$> (σ.above a w).run pk.1

def checkLower (r : Option (Challenge p)) : Algo p Bool :=
  match r with
  | none => pure false
  | some a => do
    let child ← (σ.below a).run pk.1
    let x ← ask (.encode pk.1 (leafIndex a) child σ.wcounter)
    checkUpper pk σ a (decodeW p x.1)

def checkSubject : Algo p Bool := do
  let x ← ask (.trial pk m σ.salt σ.counter)
  checkLower pk σ (decode p ((trial p).get x))

def verify (pk : PublicKey p) (msg : Tx p) (σ : Signature p) : Algo p Bool :=
  subject msg >>= fun y => checkSubject pk y σ

theorem checkUpper_bound (a : Challenge p) (r : Option (WotsWord p)) :
    Bounded (checkUpper pk σ a r) p.topCalls := by
  cases r with
  | none => exact bounded_pure _ _
  | some w =>
    rw [checkUpper,← σ.above_cost a w]
    exact isWeightBound_map _ ((σ.above a w).bound _)

theorem checkLower_bound (r : Option (Challenge p)) :
    Bounded (checkLower pk σ r) (p.bottomCalls + (1 + p.topCalls)) := by
  cases r with
  | none => exact bounded_pure _ _
  | some a =>
    rw [checkLower,← σ.below_cost a]
    exact ((σ.below a).bound _).bind fun _ =>
      (bounded_ask _).bind fun _ => checkUpper_bound pk σ a _

theorem checkSubject_bound :
    Bounded (checkSubject pk m σ) (1 + (p.bottomCalls + (1 + p.topCalls))) :=
  (bounded_ask _).bind fun _ => checkLower_bound pk σ _

theorem verify_bound (msg : Tx p) : Bounded (verify pk msg σ) p.verifyCalls :=
  (subject_bound msg).bind fun _ => checkSubject_bound pk _ σ

variable (H : Table p)

def trialAt (H : Table p) (pk : PublicKey p) (m : Subject p) (s : Salt) (c : Counter) :=
  decode p ((trial p).get (H (.trial pk m s c)))

def wotsAtHash (H : Table p) (t : DomainTag) (i : LeafIndex p) (child : Label p) (c : Counter) :=
  decodeW p (H (.encode t i child c)).1

def recovered (a : Challenge p) := eval H ((σ.below a).run pk.1)

theorem checkSubject_success (h : eval H (checkSubject pk m σ) = true) :
    ∃ (a : Challenge p) (w : WotsWord p),
      trialAt H pk m σ.salt σ.counter = some a ∧
      wotsAtHash H pk.1 (leafIndex a) (recovered pk σ H a) σ.wcounter = some w ∧
      eval H ((σ.above a w).run pk.1) = pk.2 ∧
      traceH H (checkSubject pk m σ) =
        Input.trial pk m σ.salt σ.counter ::
        (traceH H ((σ.below a).run pk.1) ++
          Input.encode pk.1 (leafIndex a) (recovered pk σ H a) σ.wcounter ::
          traceH H ((σ.above a w).run pk.1)) := by
  rw [checkSubject,eval_bind,eval_ask,trial_view] at h
  rw [checkSubject,traceH_query_bind,trial_view]
  unfold trialAt
  cases ht : decode p ((trial p).get (H (.trial pk m σ.salt σ.counter))) with
  | none => simp [ht,checkLower] at h
  | some a =>
    rw [ht,checkLower,eval_bind,eval_bind,eval_ask,encode_view] at h
    rw [checkLower,traceH_bind,traceH_query_bind,encode_view]
    unfold wotsAtHash recovered
    cases hw : decodeW p (H (.encode pk.1 (leafIndex a)
        (eval H ((σ.below a).run pk.1)) σ.wcounter)).1 with
    | none => simp [hw,checkUpper] at h
    | some w =>
      rw [hw,checkUpper,eval_map] at h
      refine ⟨a,w,rfl,?_,of_decide_eq_true h,?_⟩
      · exact hw
      · rw [checkUpper,traceH_map]

theorem verify_success (msg : Tx p) (h : eval H (verify pk msg σ) = true) :
    ∃ (a : Challenge p) (w : WotsWord p),
      trialAt H pk (eval H (subject msg)) σ.salt σ.counter = some a ∧
      wotsAtHash H pk.1 (leafIndex a) (recovered pk σ H a) σ.wcounter = some w ∧
      eval H ((σ.above a w).run pk.1) = pk.2 ∧
      traceH H (verify pk msg σ) =
        traceH H (subject msg) ++ Input.trial pk (eval H (subject msg)) σ.salt σ.counter ::
        (traceH H ((σ.below a).run pk.1) ++
          Input.encode pk.1 (leafIndex a) (recovered pk σ H a) σ.wcounter ::
          traceH H ((σ.above a w).run pk.1)) := by
  rw [verify,eval_bind] at h
  obtain ⟨a,w,ht,hw,hr,hq⟩ := checkSubject_success pk _ σ H h
  exact ⟨a,w,ht,hw,hr,by rw [verify,traceH_bind,hq]⟩

theorem verify_accept (msg : Tx p) (h : eval H (verify pk msg σ) = true) :
    (traceH H (verify pk msg σ)).length = p.verifyCalls := by
  obtain ⟨a,w,_,_,_,hq⟩ := verify_success pk σ H msg h
  rw [hq,List.length_append,subject_trace,List.length_cons,List.length_append,
    List.length_cons,Circuit.traced,Circuit.traced,Signature.below_cost,Signature.above_cost,
    Profile.verifyCalls]
  omega

end Graft
end
end
