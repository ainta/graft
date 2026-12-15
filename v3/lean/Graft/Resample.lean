module
public import Proof.MultiUser.Infrastructure.Product

@[expose] public section

/-!
# Finite probability with adaptively chosen coordinates

For a concrete run of a comparison experiment, choose one hidden coordinate.
If replacing its value leaves the choice and the test unchanged, that test
has exactly the same cost as an independent fresh trial.  No conditioning
on earlier failed guesses is necessary.  These lemmas also apply to one
slice of a longer expansion and to one entry of a random oracle.
-/

namespace Graft

open leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

noncomputable def mark (p : Prop) : ℝ≥0∞ := if p then 1 else 0

@[simp] theorem mark_true {p : Prop} (h : p) : mark p = 1 := ite_eq_left h
@[simp] theorem mark_false {p : Prop} (h : ¬p) : mark p = 0 := ite_eq_right h

theorem mark_mono {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  by_cases hp : p
  · rw [mark_true hp, mark_true (h hp)]
  · rw [mark_false hp]; exact zero_le

theorem mark_or (p q : Prop) : mark (p ∨ q) ≤ mark p + mark q := by
  by_cases hp : p <;> simp [hp, mark]

theorem mark_and (p q : Prop) : mark (p ∧ q) = mark p * mark q := by
  by_cases hp : p <;> simp [hp, mark]

theorem mark_ex_sum {ι : Type} [Fintype ι] (p : ι → Prop) :
    mark (∃ i, p i) ≤ ∑ i, mark (p i) := by
  by_cases h : ∃ i, p i
  · rw [mark_true h]
    obtain ⟨i,hi⟩ := h
    exact (mark_true hi).symm.le.trans (Finset.single_le_sum
      (f := fun i => mark (p i)) (fun _ _ => zero_le) (Finset.mem_univ i))
  · rw [mark_false h]; exact zero_le

variable {Ω A B I : Type}

theorem avg_sum [Fintype Ω] [Fintype I] (f : Ω → I → ℝ≥0∞) :
    average (fun w => ∑ i, f w i) = ∑ i, average (fun w => f w i) := by
  simp only [average, div_eq_mul_inv, ← Finset.sum_mul]
  exact congrArg (· * _) (Finset.sum_comm)

theorem avg_mark [Fintype Ω] (p : Ω → Prop) [DecidablePred p] :
    average (fun w => mark (p w)) =
      (Finset.univ.filter p).card / (Fintype.card Ω : ℝ≥0∞) := by
  rw [← average_indicator p]
  refine congrArg average (funext fun w => ?_)
  by_cases hw : p w <;> simp [hw]

theorem avg_singleton [Fintype A] (a : A) :
    average (fun x => mark (x = a)) = 1 / (Fintype.card A : ℝ≥0∞) := by
  simp [average, mark]

/-- A coupling by counting. An injection of good, losing comparison runs into
losing real runs of the same finite sample space bounds the real success
probability by the measure of the exceptional comparison runs. -/
theorem probability_le_of_injection [Fintype Ω] (real bad : Ω → Prop) (f : Ω → Ω)
    (loses : ∀ w, ¬bad w → ¬real (f w))
    (inj : ∀ w, ¬bad w → ∀ w', ¬bad w' → f w = f w' → w = w') :
    average (fun w => mark (real w)) ≤ average (fun w => mark (bad w)) := by
  rw [avg_mark, avg_mark]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
  have h : (Finset.univ.filter (fun w => ¬bad w)).card ≤
      (Finset.univ.filter (fun w => ¬real w)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, loses _ (Finset.mem_filter.mp hx).2⟩
    · intro x hx y hy hxy
      exact inj x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2 hxy
  have hr := Finset.card_filter_add_card_filter_not (s := Finset.univ) real
  have hb := Finset.card_filter_add_card_filter_not (s := Finset.univ) bad
  omega

/-- A coordinate whose replacement preserves all other coordinates. -/
structure Cell (Ω A : Type) where
  get : Ω → A
  set : Ω → A → Ω
  read : ∀ w a, get (set w a) = a
  same : ∀ w, set w (get w) = w
  twice : ∀ w a b, set (set w a) b = set w b

namespace Cell

attribute [simp] read same twice

def first : Cell (A × B) A where
  get := Prod.fst
  set w a := (a, w.2)
  read _ _ := rfl
  same _ := rfl
  twice _ _ _ := rfl

def second : Cell (A × B) B where
  get := Prod.snd
  set w b := (w.1, b)
  read _ _ := rfl
  same _ := rfl
  twice _ _ _ := rfl

def entry [DecidableEq I] (i : I) : Cell (I → A) A where
  get w := w i
  set w a := Function.update w i a
  read w a := Function.update_self i a w
  same w := Function.update_eq_self i w
  twice w a b := Function.update_idem a b w

def field [DecidableEq I] (R : I → Type) (i : I) : Cell ((j : I) → R j) (R i) where
  get w := w i
  set w a := Function.update w i a
  read w a := Function.update_self i a w
  same w := Function.update_eq_self i w
  twice w a b := Function.update_idem a b w

def through (e : Ω ≃ A) : Cell Ω A where
  get := e
  set _ a := e.symm a
  read _ a := e.apply_symm_apply a
  same w := e.symm_apply_apply w
  twice _ _ _ := rfl

def comp (c : Cell Ω A) (d : Cell A B) : Cell Ω B where
  get w := d.get (c.get w)
  set w b := c.set w (d.set (c.get w) b)
  read := by simp
  same := by simp
  twice := by simp

variable [Fintype Ω] [Fintype A] [Nonempty A]

/-- Resampling the coordinate chosen on each eligible run, by an
involution of the run and an extra independent value. -/
theorem resample (eligible : Ω → Prop) (pick : Ω → Cell Ω A)
    (stable : ∀ w, eligible w → ∀ a, let w' := (pick w).set w a
        eligible w' ∧ pick w' = pick w) (f : Ω → ℝ≥0∞) :
    average (fun w => mark (eligible w) * f w) =
      average (fun w => mark (eligible w) * average (fun a => f ((pick w).set w a))) := by
  let flip : Ω × A → Ω × A := fun z =>
    if eligible z.1 then ((pick z.1).set z.1 z.2, (pick z.1).get z.1) else z
  have hf : Function.Involutive flip := by
    rintro ⟨w,a⟩
    by_cases he : eligible w
    · obtain ⟨he', hp⟩ := stable w he a
      simp only [flip, ite_eq_left he, ite_eq_left he', hp, same, read, twice]
    · simp [flip, he]
  let test : Ω × A → ℝ≥0∞ := fun z => mark (eligible z.1) * f z.1
  have h := average_equiv (Function.Involutive.toPerm flip hf) test
  rw [average_prod, average_prod test] at h
  change average (fun w => average (fun a => test (flip (w,a)))) =
    average (fun w => average (fun a : A => mark (eligible w) * f w)) at h
  simp only [average_const] at h
  rw [← h]
  refine congrArg average (funext fun w => ?_)
  rw [← average_const_mul]
  refine congrArg average (funext fun a => ?_)
  by_cases he : eligible w
  · have he' := (stable w he a).1
    simp only [test, flip, ite_eq_left he, mark_true he, mark_true he']
  · simp [test, flip, he]

theorem sample (c : Cell Ω A) (f : Ω → ℝ≥0∞) :
    average f = average (fun w => average (fun a => f (c.set w a))) := by
  simpa using resample (fun _ => True) (fun _ => c) (fun _ _ _ => ⟨trivial, rfl⟩) f

theorem uniform [Nonempty Ω] (c : Cell Ω A) (f : A → ℝ≥0∞) :
    average (fun w => f (c.get w)) = average f := by
  rw [sample c]
  simp only [read, average_const]

/-- Adaptive testing of one hidden coordinate. The eligible runs are
counted explicitly, so mutually exclusive oracle roles can share a budget. -/
theorem charge (eligible hit : Ω → Prop) (pick : Ω → Cell Ω A)
    (stable : ∀ w, eligible w → ∀ a, let w' := (pick w).set w a
        eligible w' ∧ pick w' = pick w)
    (rate : Ω → ℝ≥0∞)
    (price : ∀ w, eligible w →
      average (fun a => mark (hit ((pick w).set w a))) ≤ rate w) :
    average (fun w => mark (eligible w ∧ hit w)) ≤
      average (fun w => mark (eligible w) * rate w) := by
  simp only [mark_and]
  rw [resample eligible pick stable]
  apply average_mono
  intro w
  by_cases he : eligible w
  · simp only [mark_true he, one_mul]; exact price w he
  · simp [he]

end Cell
end Graft

end
