module
public import Graft.Algo

@[expose] public section

/-!
# Message processing for GP2 and GP5

GP2 accepts a length-limited context and message and obtains its subject
by prehashing. GP5 accepts exactly 40 bytes and uses them directly. It
has zero prehash cost and is injective without any oracle condition.
-/

noncomputable section
namespace Graft
open Expansion leanSphincs.Transfer
open scoped Classical

inductive Tx (p : Profile) where
  | fixed (h : p.eth) (m : Subject p)
  | raw (h : ¬p.eth) (m : Message)

variable {p : Profile} [Layout p]

def Profile.preCalls (p : Profile) := if p.eth then 0 else 1

theorem Profile.pre_le (p : Profile) : p.preCalls ≤ 1 := by
  unfold Profile.preCalls
  split <;> decide

set_option exponentiation.threshold 512 in
def preEquiv (h : ¬p.eth) : Prehash ≃ Subject p :=
  finCongr (by rw [Profile.msgBytes,ite_eq_right h])

def subject : Tx p → Algo p (Subject p)
  | .fixed _ m => pure m
  | .raw h m => (fun x => preEquiv h (pre.get x)) <$> ask (.pre m)

theorem subject_bound (m : Tx p) : Bounded (subject m) p.preCalls := by
  cases m with
  | fixed => exact bounded_pure _ _
  | raw h m =>
    rw [Profile.preCalls,ite_eq_right h,subject]
    exact isWeightBound_map _ (bounded_ask _)

theorem subject_trace (H : Table p) (m : Tx p) :
    (traceH H (subject m)).length = p.preCalls := by
  cases m with
  | fixed h m => simp [subject, Profile.preCalls,h]
  | raw h m => simp [subject,Profile.preCalls,h,traceH_map]

theorem subject_kind (H : Table p) (m : Tx p) {q : Input p}
    (hq : q ∈ traceH H (subject m)) : ∃ x, q = .pre x := by
  cases m with
  | fixed => simp [subject] at hq
  | raw h m =>
    simp [subject,traceH_map] at hq
    exact ⟨m,hq⟩

def PreUnique (H : Table p) (qs : List (Input p)) : Prop :=
  ∀ x y, Input.pre x ∈ qs → Input.pre y ∈ qs →
    pre.get (H (.pre x)) = pre.get (H (.pre y)) → x = y

theorem subject_injective (H : Table p) (qs : List (Input p)) (hu : PreUnique H qs)
    (x y : Tx p) (hx : traceH H (subject x) ⊆ qs)
    (hy : traceH H (subject y) ⊆ qs)
    (he : eval H (subject x) = eval H (subject y)) : x = y := by
  cases x with
  | fixed h x =>
    cases y with
    | fixed _ y =>
      simp only [subject,eval_pure] at he
      exact congrArg (Tx.fixed h) he
    | raw h' y => contradiction
  | raw h x =>
    cases y with
    | fixed h' y => contradiction
    | raw _ y =>
      simp only [subject,eval_map,eval_ask,pre_view] at he
      simp only [subject,traceH_map,traceH_ask] at hx hy
      exact congrArg (Tx.raw h) (hu x y (hx List.mem_cons_self) (hy List.mem_cons_self)
        ((preEquiv h).injective he))

theorem subject_eth (h : p.eth) (H : Table p) :
    Function.Injective (fun x => eval H (subject (p := p) x)) := by
  intro x y he
  cases x <;> cases y <;> try contradiction
  exact congrArg (Tx.fixed h) he

end Graft
end
end
