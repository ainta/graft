module
public import Graft.Codec

@[expose] public section

/-!
# Exact costs of fresh accepted trials

The averaged cap here is the expected largest covered fraction over all
keys, evaluated on complete planned histories. A stopping-time argument
for the chosen key is unnecessary. The same rejection-sampling argument
bounds the coincidence of two independent one-time encodings.
-/

namespace Graft
open leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

namespace Search

variable {R A : Type} [Fintype R] [Fintype A] {d : R → Option A} {m : ℕ}

theorem Balanced.single (hd : Balanced d m) (a : A) :
    average (fun x => mark (d x = some a)) = (m : ℝ≥0∞) / Fintype.card R := by
  have hc := hd a
  rw [Fintype.card_subtype] at hc
  rw [avg_mark,hc]

theorem Balanced.test (hd : Balanced d m) (P : A → Prop) [DecidablePred P] :
    average (fun x => mark (∃ a, d x = some a ∧ P a)) =
      (Finset.univ.filter P).card * ((m : ℝ≥0∞) / Fintype.card R) := by
  have eq (x : R) : mark (∃ a, d x = some a ∧ P a) =
      ∑ a, if P a then mark (d x = some a) else 0 := by
    cases h : d x with
    | none => simp [mark]
    | some a =>
      have e (b : A) : (if P b then mark (some a = some b) else 0) =
          if a = b then mark (P a) else 0 := by
        by_cases he : a = b
        · subst b; by_cases hp : P a <;> simp [hp]
        · simp [he]
      simp_rw [e]
      simp
  simp_rw [eq]
  rw [avg_sum]
  have eq' (a : A) : average (fun x => if P a then mark (d x = some a) else 0) =
      if P a then (m : ℝ≥0∞) / Fintype.card R else 0 := by
    by_cases hp : P a
    · simp only [ite_eq_left hp,hd.single]
    · simp [hp,average]
  simp_rw [eq']
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- The event of an actual successful landing, with no dummy used. -/
def Lands {J : ℕ} (d : R → Option A) (t : Fin J → R) (a : A) : Prop :=
  ∃ c, first (fun i => d (t i)) = some (c,a)

theorem Balanced.landing [Nonempty R] [Nonempty A] (hd : Balanced d m) (J : ℕ) (a : A) :
    average (fun t : Fin J → R => mark (Lands d t a)) ≤ 1 / (Fintype.card A : ℝ≥0∞) := by
  rw [← avg_singleton a, ← Cell.uniform (accepted J hd)]
  rw [average_prod]
  refine average_mono fun t => ?_
  rw [← average_const (α := A) (mark (Lands d t a))]
  refine average_mono fun dummy => mark_mono ?_
  rintro ⟨c,hc⟩
  exact fill_some hc dummy

/-- The target can be random as long as it does not depend on the trial table. -/
theorem Balanced.landing_independent {Ω : Type} [Fintype Ω] [Nonempty R] [Nonempty A]
    (hd : Balanced d m) {J : ℕ} (c : Cell Ω (Fin J → R)) (target : Ω → A)
    (fixed : ∀ w t, target (c.set w t) = target w) :
    average (fun w => mark (Lands d (c.get w) (target w))) ≤
      1 / (Fintype.card A : ℝ≥0∞) := by
  rw [Cell.sample c]
  simp only [Cell.read, fixed]
  exact average_le_of_le (fun w => hd.landing J (target w))

end Search

abbrev Plan (p : Profile) (users quota : ℕ) := Fin users → Fin quota → Challenge p

noncomputable def fraction (p : Profile) (openings : List (Challenge p)) : ℝ≥0∞ :=
  coveredFraction (Covers p) p.h p.h openings

noncomputable def largest {p : Profile} {users quota : ℕ} (t : Plan p users quota) :=
  ⨆ u, fraction p (List.ofFn (t u))

noncomputable def tau (p : Profile) : ℝ≥0∞ :=
  (challengeCopies p : ℝ≥0∞) * Fintype.card (Challenge p) / 2^p.sampleBits

noncomputable def eta (p : Profile) : ℝ≥0∞ :=
  (wotsCopies p : ℝ≥0∞) / 2^256

theorem rate_wots (p : Profile) (w : WotsWord p) :
    average (fun x => mark (decodeW p x = some w)) = eta p := by
  rw [(decodeW_balanced p).single]
  simp only [Bits, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, eta]

theorem rate_message (p : Profile) [Nonempty (Challenge p)] (l : List (Challenge p)) :
    average (fun x => mark (∃ a, decode p x = some a ∧ Covered p l a)) =
      tau p * fraction p l := by
  rw [(decode_balanced p).test (Covered p l)]
  have hc : Fintype.card (Challenge p) = 2 ^ p.h * Fintype.card (Selection p) := by
    simp only [Challenge, Fintype.card_prod, Fintype.card_fin]
  have hp : (Fintype.card (Challenge p) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht : (Fintype.card (Challenge p) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc' : (Fintype.card (Challenge p) : ℝ≥0∞) = 2 ^ p.h * Fintype.card (Selection p) := by
    exact_mod_cast hc
  unfold tau fraction coveredFraction
  rw [← hc']
  simp only [Trial,Bits,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  let N : ℝ≥0∞ := Fintype.card (Challenge p)
  let m : ℝ≥0∞ := challengeCopies p
  let k : ℝ≥0∞ := (Finset.univ.filter (Covered p l)).card
  change k * (m / 2 ^ p.sampleBits) = m * N / 2 ^ p.sampleBits * (k / N)
  calc
    k * (m / 2 ^ p.sampleBits) = k * (m / 2 ^ p.sampleBits) * (N * N⁻¹) := by
      rw [ENNReal.mul_inv_cancel hp ht, mul_one]
    _ = _ := by simp only [div_eq_mul_inv]; ac_rfl

theorem covered_mono (p : Profile) {l l' : List (Challenge p)} (h : l ⊆ l')
    {a : Challenge p} (hc : Covered p l a) : Covered p l' a := by
  apply covers_mono p _ _ _ _ hc
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hz
  exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨h h₁,h₂⟩,rfl⟩

theorem rate_against_plan {p : Profile} [Nonempty (Challenge p)] {n r : ℕ}
    (t : Plan p n r) (u : Fin n) {l : List (Challenge p)} (h : l ⊆ List.ofFn (t u)) :
    average (fun x => mark (∃ a, decode p x = some a ∧ Covered p l a)) ≤
      tau p * largest t := by
  refine (average_mono (g := fun x => mark (∃ a, decode p x = some a ∧
    Covered p (List.ofFn (t u)) a)) (fun x => mark_mono ?_)).trans ?_
  · rintro ⟨a,ha,hc⟩
    exact ⟨a,ha,covered_mono p h hc⟩
  · rw [rate_message]
    exact mul_le_mul' le_rfl (le_iSup (fun u => fraction p (List.ofFn (t u))) u)

abbrev Tapes (p : Profile) (n r : ℕ) :=
  Fin n → Fin r → (Counter → Trial p) × Challenge p

noncomputable def planned (p : Profile) [Nonempty (Challenge p)] (n r : ℕ) :
    Cell (Tapes p n r) (Plan p n r) :=
  Cell.family (fun _ => Cell.family (fun _ => Search.accepted _ (decode_balanced p)))

theorem Cell.family_get {Ω A I : Type} (d : I → Cell Ω A) (w : I → Ω) (i : I) :
    (Cell.family d).get w i = (d i).get (w i) := rfl

theorem Cell.comp_get {Ω A B : Type} (c : Cell Ω A) (d : Cell A B) (w : Ω) :
    (c.comp d).get w = d.get (c.get w) := rfl

theorem Search.accepted_pair {R A : Type} [Fintype R] [Fintype A] [Nonempty A]
    {d : R → Option A} {m J : ℕ} (hd : Search.Balanced d m) (t : (Fin J → R) × A) :
    (Search.accepted J hd).get t = Search.fill (fun i => d (t.1 i)) t.2 := rfl

set_option maxRecDepth 4000

theorem planned_ok (p : Profile) [Nonempty (Challenge p)] {n r : ℕ}
    (w : Tapes p n r) (u : Fin n) (j : Fin r) (c : Counter) (a : Challenge p)
    (h : Search.first (fun i => decode p ((w u j).1 i)) = some (c,a)) :
    (planned p n r).get w u j = a := by
  unfold planned
  rw [Cell.family_get, Cell.family_get]
  rw [Search.accepted_pair]
  exact Search.fill_some h (w u j).2
 
theorem mean_largest {Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Profile)
    [Nonempty (Challenge p)] {n r : ℕ} (c : Cell Ω (Tapes p n r)) :
    average (fun w => largest ((planned p n r).get (c.get w))) = maxCover p n r := by
  have h := (c.comp (planned p n r)).uniform (fun t => largest (p := p) t)
  simp only [Cell.comp_get] at h
  unfold maxCover coverMax
  exact h

end Graft
end
