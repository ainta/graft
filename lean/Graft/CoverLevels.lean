module

public import Graft.CoverSecond
public import Proof.MultiUser.Cover.Weights

@[expose] public section

/-!
# Splitting graph histories by their number of visits

Only histories with at most m visits are charged to the second moment.
The remainder is charged to the first moment. In particular there is no
uncontrolled binomial tail from truncation inside a square root.
-/
open scoped ENNReal
open leanSphincs.MultiUser.Cover
noncomputable section
namespace Graft.Second

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [Nonempty I] [Nonempty S]

def light (m : ℕ) (f : List S → ℝ) (X : List S) : ℝ :=
  if X.length ≤ m then f X else 0

def WSum (P u : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m+1), P j * u j

def high (u : ℕ → ℝ) (m : ℕ) (j : ℕ) := if j ≤ m then 0 else u j

theorem high_bound (f : List S → ℝ) (r L m : ℕ) (i : I)
    (hf : ∀ X, 0 ≤ f X) (hf' : ∀ X, f X ≤ 1) (P u : ℕ → ℝ) (T : ℝ)
    (hu : ∀ j ≤ L, selectionMean j f ≤ u j)
    (hP : ∀ j ≤ L, binomialWeight (Fintype.card I) r j ≤ P j)
    (hT : ∑ j ∈ Finset.Ico (L+1) (r+1), binomialWeight (Fintype.card I) r j ≤ T) :
    instanceMean r (fun X => f X - light m f X) i ≤ WSum P (high u m) L + T := by
  have h0 : ∀ X, 0 ≤ f X - light m f X := by
    intro X
    by_cases ht : X.length ≤ m <;> simp [light, ht, hf]
  have h1 : ∀ X, f X - light m f X ≤ 1 := by
    intro X
    by_cases ht : X.length ≤ m <;> simp [light, ht, hf']
  rw [← mul_one T]
  apply instanceMean_le_levels r L _ i h0 h1 (high u m) P T _ hP hT
  intro j hj
  by_cases hm : j ≤ m
  · simp [selectionMean, light, high, hm, mean_const]
  · simpa [selectionMean, light, high, hm] using hu j hj

theorem square_bound (f : List S → ℝ) (r m : ℕ) (i : I)
    (P v : ℕ → ℝ) (hv : ∀ j ≤ m, selectionMean j (fun X => (f X)^2) ≤ v j)
    (hP : ∀ j ≤ m, binomialWeight (Fintype.card I) r j ≤ P j) :
    instanceMean r (fun X => light m f X ^ 2) i ≤ WSum P v m := by
  have hx : ∀ j, 0 ≤ selectionMean j (fun X => f X ^ 2) := fun _ =>
    mean_nonneg (fun _ => sq_nonneg _)
  have hw := fun j => binomialWeight_nonneg (M := Fintype.card I) Fintype.card_pos r j
  rw [instanceMean_eq_sum, ← Finset.sum_filter_add_sum_filter_not
    (Finset.range (r+1)) (fun j => j ≤ m)]
  have he : ∀ j ∈ (Finset.range (r+1)).filter (fun j => ¬ j ≤ m),
      binomialWeight (Fintype.card I) r j * selectionMean j (fun X => light m f X ^ 2) = 0 := by
    intro j hj
    simp [selectionMean, light, (Finset.mem_filter.mp hj).2, mean_const]
  rw [Finset.sum_eq_zero he, add_zero]
  refine (Finset.sum_le_sum (g := fun j => P j * v j) ?_).trans ?_
  · intro j hj
    have hm := (Finset.mem_filter.mp hj).2
    have hb := mul_le_mul (hP j hm) (hv j hm) (hx j) ((hw j).trans (hP j hm))
    simpa [selectionMean, light, hm] using hb
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
    · intro j hj _
      have hm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact mul_nonneg ((hw j).trans (hP j hm)) ((hx j).trans (hv j hm))

structure Levels (f : List S → ℝ) (h r : ℕ) where
  L : ℕ
  m : ℕ
  P : ℕ → ℝ
  u : ℕ → ℝ
  v : ℕ → ℝ
  T : ℝ
  hm : m ≤ L
  hu : ∀ j ≤ L, selectionMean j f ≤ u j
  hv : ∀ j ≤ m, selectionMean j (fun X => f X ^ 2) ≤ v j
  hP : ∀ j ≤ L, binomialWeight (2^h) r j ≤ P j
  hT : ∑ j ∈ Finset.Ico (L+1) (r+1), binomialWeight (2^h) r j ≤ T

variable {covers : List S → S → Prop} {h r : ℕ}

omit [Nonempty I] [DecidableEq I] [Fintype I] in
theorem Levels.first (B : Levels (instanceFraction covers) h r) (i : Fin (2^h)) :
    instanceMean r (instanceFraction covers) i ≤ WSum B.P B.u B.L + B.T := by
  rw [← mul_one B.T]
  apply instanceMean_le_levels r B.L _ i (instanceFraction_nonneg covers)
    (instanceFraction_le_one covers) _ _ _ B.hu
  · simpa only [Fintype.card_fin] using B.hP
  · simpa only [Fintype.card_fin] using B.hT

def Levels.second (B : Levels (instanceFraction covers) h r) (N : ℕ) (w : ℝ) :=
  w/2 + N * ((WSum B.P B.v B.m / 2^h + (WSum B.P B.u B.L + B.T)^2) / (2*w) +
    (WSum B.P (high B.u B.m) B.L + B.T))

omit [Nonempty I] [DecidableEq I] [Fintype I] in
theorem Levels.maximum (B : Levels (instanceFraction covers) h r)
    (hmono : ∀ L L' s, L ⊆ L' → covers L s → covers L' s)
    (N : ℕ) (w : ℝ) (hw : 0 < w) :
    coverMax covers h h N r ≤ ENNReal.ofReal (B.second N w) := by
  have hh : ∀ X, 0 ≤ light B.m (instanceFraction covers) X := by
    intro X
    simp only [light]
    split
    · exact instanceFraction_nonneg _ _
    · exact le_rfl
  have he : ∀ X, light B.m (instanceFraction covers) X ≤ instanceFraction covers X := by
    intro X
    simp only [light]
    split
    · exact le_rfl
    · exact instanceFraction_nonneg _ _
  apply coverMax_second covers hmono N h r _ hh he _ _ _ w hw B.first
  · intro i
    apply square_bound _ _ _ _ _ _ B.hv
    rw [Fintype.card_fin]
    exact fun j hj => B.hP j (hj.trans B.hm)
  · intro i
    apply high_bound _ _ _ _ _ (instanceFraction_nonneg covers) (instanceFraction_le_one covers)
      _ _ _ B.hu
    · simpa only [Fintype.card_fin] using B.hP
    · simpa only [Fintype.card_fin] using B.hT

end Graft.Second
end
