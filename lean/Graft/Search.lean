module
public import Graft.Resample

@[expose] public section

/-!
# Bounded rejection sampling

The first valid counter is unique. A search reads only its failed prefix
and the successful trial, if any. Replacing everything after the prefix
does not change the search. Equal-sized fibres of the accepted values
make the first accepted output uniform. On exhaustion we use an independent
dummy only in the analysis, without providing an opening to the adversary.
-/

namespace Graft

open leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

namespace Cell

variable {Ω A I J : Type}

def family (c : I → Cell Ω A) : Cell (I → Ω) (I → A) where
  get f i := (c i).get (f i)
  set f a i := (c i).set (f i) (a i)
  read _ _ := funext fun _ => Cell.read _ _ _
  same _ := funext fun _ => Cell.same _ _
  twice _ _ _ := funext fun _ => Cell.twice _ _ _ _

/-- Expose a subtable using distinct indices. -/
noncomputable def restrict (e : J → I) (he : Function.Injective e) :
    Cell (I → A) (J → A) where
  get f j := f (e j)
  set f a i := if h : ∃ j, e j = i then a h.choose else f i
  read f a := funext fun j => by
    have h : ∃ k, e k = e j := ⟨j,rfl⟩
    simp only [dite_eq_left h, he h.choose_spec]
  same f := funext fun i => by
    split
    · rename_i hi; exact congrArg f hi.choose_spec
    · rfl
  twice f a b := funext fun i => by
    by_cases h : ∃ j, e j = i
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h]

/-- A statistic with equally many preimages of each value is a coordinate. -/
noncomputable def ofEqual [Fintype Ω] [Nonempty A] (read : Ω → A)
    (equal : ∀ a b, Fintype.card {w // read w = a} = Fintype.card {w // read w = b}) :
    Cell Ω A :=
  let a₀ : A := Classical.arbitrary A
  let lift := fun a => Fintype.equivOfCardEq (equal a a₀)
  let e := (Equiv.sigmaFiberEquiv read).symm.trans (Equiv.sigmaEquivProdOfEquiv lift)
  (through e).comp first

@[simp] theorem ofEqual_get [Fintype Ω] [Nonempty A] (read : Ω → A)
    (equal : ∀ a b, Fintype.card {w // read w = a} = Fintype.card {w // read w = b})
    (w : Ω) : (ofEqual read equal).get w = read w := rfl

/-- A symmetry of a coordinate can be applied while fixing all others. -/
def perm (c : Cell Ω A) (e : Equiv.Perm A) : Equiv.Perm Ω where
  toFun w := c.set w (e (c.get w))
  invFun w := c.set w (e.symm (c.get w))
  left_inv := by intro; simp
  right_inv := by intro; simp

@[simp] theorem perm_get (c : Cell Ω A) (e : Equiv.Perm A) (w : Ω) :
    c.get (c.perm e w) = e (c.get w) := c.read _ _

end Cell

namespace Search

variable {J : ℕ} {A B R : Type}

/-- The counter is reached, independently of the answer at that counter. -/
def Active (t : Fin J → Option A) (c : Fin J) : Prop :=
  ∀ i, i < c → t i = none

theorem active_congr {t t' : Fin J → Option A} {c : Fin J}
    (h : ∀ i, i < c → t i = t' i) : Active t c ↔ Active t' c :=
  ⟨fun a i hi => (h i hi).symm.trans (a i hi), fun a i hi => (h i hi).trans (a i hi)⟩

noncomputable def first (t : Fin J → Option A) : Option (Fin J × A) :=
  let s := Finset.univ.filter (fun i => t i ≠ none)
  if h : s.Nonempty then
    let i := s.min' h
    (t i).map (i, ·)
  else none

theorem first_some {t : Fin J → Option A} {c : Fin J} {a : A} :
    first t = some (c,a) ↔ Active t c ∧ t c = some a := by
  let s := Finset.univ.filter (fun i => t i ≠ none)
  have hm (i : Fin J) : i ∈ s ↔ t i ≠ none := by simp [s]
  change (if h : s.Nonempty then (t (s.min' h)).map (s.min' h, ·) else none) = _ ↔ _
  by_cases h : s.Nonempty
  · rw [dite_eq_left h]
    constructor
    · intro hc
      obtain ⟨b,hb,hp⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      exact ⟨fun i hi => by
        by_contra bad
        exact not_le_of_gt hi (s.min'_le i ((hm i).mpr bad)), hb⟩
    · rintro ⟨hc, ha⟩
      have hc' : c ∈ s := (hm c).mpr (by rw [ha]; simp)
      have he : s.min' h = c := le_antisymm (s.min'_le c hc') (le_of_not_gt (fun he =>
        (hm _).mp (s.min'_mem h) (hc _ he)))
      rw [he, ha]
      rfl
  · rw [dite_eq_right h]
    constructor
    · intro hh; contradiction
    rintro ⟨_,ha⟩
    exact absurd ⟨c,(hm c).mpr (by rw [ha]; simp)⟩ h

theorem first_none {t : Fin J → Option A} :
    first t = none ↔ ∀ c, t c = none := by
  let s := Finset.univ.filter (fun i => t i ≠ none)
  have hm (i : Fin J) : i ∈ s ↔ t i ≠ none := by simp [s]
  change (if h : s.Nonempty then (t (s.min' h)).map (s.min' h, ·) else none) = _ ↔ _
  by_cases h : s.Nonempty
  · have ha := (hm _).mp (s.min'_mem h)
    rw [dite_eq_left h, Option.map_eq_none_iff]
    exact ⟨fun hx => absurd hx ha, fun hx => hx _⟩
  · rw [dite_eq_right h]
    exact ⟨fun _ c => by by_contra bad; exact h ⟨c, (hm c).mpr bad⟩, fun _ => rfl⟩

/-- Only trials actually reached by the search need to agree. -/
theorem first_congr {t t' : Fin J → Option A} (h : ∀ i, Active t i → t i = t' i) :
    first t = first t' := by
  cases hc : first t with
  | none =>
    have hh := first_none.mp hc
    exact (first_none.mpr fun c => (h c fun i _ => hh i).symm.trans (hh c)).symm
  | some v =>
    obtain ⟨c,a⟩ := v
    obtain ⟨ha,hc'⟩ := first_some.mp hc
    exact (first_some.mpr ⟨fun i hi =>
      (h i (fun j hj => ha j (hj.trans hi))).symm.trans (ha i hi),
      (h c ha).symm.trans hc'⟩).symm

theorem first_map (t : Fin J → Option A) (f : A → B) :
    first (fun i => (t i).map f) = (first t).map (fun z => (z.1,f z.2)) := by
  cases hc : first t with
  | none =>
    exact first_none.mpr fun c => by rw [first_none.mp hc c]; rfl
  | some v =>
    obtain ⟨c,a⟩ := v
    obtain ⟨ha,hc'⟩ := first_some.mp hc
    exact first_some.mpr ⟨fun i hi => by simp only [ha i hi, Option.map_none], by simp only [hc', Option.map_some]⟩

noncomputable def fill (t : Fin J → Option A) (dummy : A) :=
  ((first t).map Prod.snd).getD dummy

theorem fill_some {t : Fin J → Option A} {c : Fin J} {a : A}
    (h : first t = some (c,a)) (dummy : A) : fill t dummy = a := by
  rw [fill,h]; rfl

theorem fill_map (t : Fin J → Option A) (f : A → B) (dummy : A) :
    fill (fun i => (t i).map f) (f dummy) = f (fill t dummy) := by
  unfold fill
  rw [first_map]
  cases first t <;> rfl

variable [Fintype R]

/-- Every accepted value has exactly the same number of preimages. -/
def Balanced (decode : R → Option A) (copies : ℕ) : Prop :=
  ∀ a, Fintype.card {x // decode x = some a} = copies

theorem relabel {d : R → Option A} {m : ℕ} (hd : Balanced d m) (e : Equiv.Perm A) :
    ∃ s : Equiv.Perm R, ∀ x, d (s x) = (d x).map e := by
  let lift := Equiv.optionCongr e
  have hcard (y : Option A) : Fintype.card {x // d x = y} =
      Fintype.card {x // d x = lift y} := by
    cases y with
    | none => rfl
    | some a => exact (hd a).trans (hd (e a)).symm
  let f := fun y => Fintype.equivOfCardEq (hcard y)
  let s := (Equiv.sigmaFiberEquiv d).symm.trans
    ((Equiv.sigmaCongr lift f).trans (Equiv.sigmaFiberEquiv d))
  exact ⟨s,fun x => (f (d x) ⟨x,rfl⟩).property⟩

/-- The complete search output, padded with a dummy on failure, is one
uniform coordinate of the coins used for that search. -/
noncomputable def accepted [Fintype A] [Nonempty A] (J : ℕ) {d : R → Option A} {m : ℕ}
    (hd : Balanced d m) : Cell ((Fin J → R) × A) A := by
  let target : (Fin J → R) × A → A := fun z => fill (fun i => d (z.1 i)) z.2
  refine Cell.ofEqual target (fun a b => ?_)
  let e := Equiv.swap a b
  obtain ⟨s,hs⟩ := relabel hd e
  let lift := Equiv.prodCongr (Equiv.piCongrRight (fun _ : Fin J => s)) e
  refine Fintype.card_congr (Equiv.subtypeEquiv lift (fun z => ?_))
  change target z = a ↔ fill (fun i => d (s (z.1 i))) (e z.2) = b
  simp only [hs, fill_map]
  exact ⟨fun h => (congrArg e h).trans (Equiv.swap_apply_left _ _), fun h =>
    e.injective (h.trans (Equiv.swap_apply_left _ _).symm)⟩

@[simp] theorem accepted_get [Fintype A] [Nonempty A] {d : R → Option A} {m : ℕ}
    (hd : Balanced d m) (t : Fin J → R) (a : A) :
    (accepted J hd).get (t,a) = fill (fun i => d (t i)) a := rfl

end Search
end Graft

end
