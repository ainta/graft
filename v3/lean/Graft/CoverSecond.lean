module

public import Graft.CoverageSpec
public import Proof.MultiUser.Cover.Levels
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-!
# Second moments for the largest covered fraction

Write the contribution at a graph as the sum of a light part and a rare
remainder. The light part can depend on the order of signing requests.
For off-diagonal terms use the full covered fraction, which is monotone
in the set of prior disclosures. This permits the use of the occupancy
inequality without requiring the clipped functions to be set-monotone.
-/
open scoped ENNReal
open leanSphincs.MultiUser.Cover

noncomputable section
namespace Graft.Second
set_option maxHeartbeats 1200000

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [Nonempty I] [Nonempty S]
abbrev Hist (I S : Type) (r : ℕ) := Fin r → I × S
abbrev Many (I S : Type) (N r : ℕ) := Fin N → Hist I S r

def atGraph (f : List S → ℝ) (r : ℕ) (X : Hist I S r) (i : I) :=
  f (openedAt (List.ofFn X) i)

def total (f : List S → ℝ) (r : ℕ) (X : Hist I S r) :=
  ∑ i, atGraph f r X i

/-- Two different graph indices are negatively associated under uniform draws. -/
theorem cross (r : ℕ) (f : List S → ℝ) (hpos : ∀ L, 0 ≤ f L)
    (hmono : ∀ L L', L ⊆ L' → f L ≤ f L') (i j : I) (hij : i ≠ j) :
    mean (fun X : Hist I S r => atGraph f r X i * atGraph f r X j) ≤
      instanceMean r f i * instanceMean r f j := by
  classical
  let g (k : I) (L : List S) := if k = i ∨ k = j then f L else 1
  have hh := mean_prod_le_prod_mean r g
    (fun k L => by dsimp [g]; split <;> [exact hpos L; exact zero_le_one])
    (fun k L L' h => by dsimp [g]; split <;> [exact hmono _ _ h; exact le_rfl])
  have eq (a : I → ℝ) :
      (∏ k : I, if k = i ∨ k = j then a k else 1) = a i * a j := by
    have e (k : I) : (if k = i ∨ k = j then a k else 1) =
        (if k = i then a k else 1) * (if k = j then a k else 1) := by
      by_cases h : k = i
      · subst k; simp [hij]
      · simp [h]
    simp_rw [e]
    rw [Finset.prod_mul_distrib]
    simp
  have ha (X : Hist I S r) :
      (∏ k, g k (openedAt (List.ofFn X) k)) = atGraph f r X i * atGraph f r X j :=
    eq (atGraph f r X)
  have hb (k : I) : mean (fun X : Hist I S r => g k (openedAt (List.ofFn X) k)) =
      if k = i ∨ k = j then instanceMean r f k else 1 := by
    by_cases h : k = i ∨ k = j
    · simp only [g,ite_eq_left h]; rfl
    · simp only [g,ite_eq_right h,mean_const]
  simp_rw [ha,hb] at hh
  exact hh.trans_eq (eq (instanceMean r f))

omit [Nonempty I] [Nonempty S] in
theorem sum_mean_le (r : ℕ) (f : List S → ℝ) (a : ℝ)
    (h : ∀ i : I, instanceMean r f i ≤ a) :
    mean (total (I := I) f r) ≤ (Fintype.card I : ℝ) * a := by
  unfold total
  rw [mean_sum]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

theorem square_total (r : ℕ) (f c : List S → ℝ)
    (hmono : ∀ L L', L ⊆ L' → f L ≤ f L')
    (hpos : ∀ L, 0 ≤ c L) (hs : ∀ L, c L ≤ f L)
    (a v : ℝ) (hmean : ∀ i : I, instanceMean r f i ≤ a)
    (hvar : ∀ i : I, instanceMean r (fun L => c L ^ 2) i ≤ v) :
    mean (fun X : Hist I S r => (total c r X)^2) ≤
      (Fintype.card I : ℝ) * (v + Fintype.card I * a^2) := by
  classical
  have hp (L : List S) := (hpos L).trans (hs L)
  have hn (i : I) : 0 ≤ instanceMean r f i := mean_nonneg fun _ => hp _
  have he (i j : I) :
      mean (fun X : Hist I S r => atGraph c r X i * atGraph c r X j) ≤
        (if j = i then v else 0) + a^2 := by
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl]
      simp only [← sq]
      exact (hvar i).trans (le_add_of_nonneg_right (sq_nonneg a))
    rw [ite_eq_right e,zero_add,sq]
    calc
      _ ≤ mean (fun X : Hist I S r => atGraph f r X i * atGraph f r X j) :=
        mean_mono fun _ => mul_le_mul (hs _) (hs _) (hpos _) (hp _)
      _ ≤ _ := (cross r f hp hmono i j (Ne.symm e)).trans <|
        mul_le_mul (hmean i) (hmean j) (hn j) ((hn i).trans (hmean i))
  simp only [total,sq,Finset.sum_mul,Finset.mul_sum]
  rw [mean_sum]
  calc
    _ ≤ ∑ _ : I, (v + (Fintype.card I : ℝ) * (a*a)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mean_sum]
      refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => he j i).trans_eq ?_
      simp [Finset.sum_add_distrib,sq]
    _ = _ := by simp [mul_add]

omit [Nonempty I] [Nonempty S] [Fintype S] in
theorem total_sub (r : ℕ) (f c : List S → ℝ) (X : Hist I S r) :
    total (fun L => f L - c L) r X = total f r X - total c r X := by
  simp only [total,atGraph,Finset.sum_sub_distrib]

theorem maximum (N r : ℕ) (f c : List S → ℝ)
    (hmono : ∀ L L', L ⊆ L' → f L ≤ f L') (hc : ∀ L, 0 ≤ c L)
    (hs : ∀ L, c L ≤ f L) (a v t w : ℝ) (hw : 0 < w)
    (hmean : ∀ i : I, instanceMean r f i ≤ a)
    (hvar : ∀ i : I, instanceMean r (fun L => c L ^ 2) i ≤ v)
    (htail : ∀ i : I, instanceMean r (fun L => f L - c L) i ≤ t)
    (pick : Many I S N r → Fin N) :
    mean (fun X : Many I S N r => total f r (X (pick X))) ≤
      w/2 + ↑N * (((Fintype.card I : ℝ) * (v + Fintype.card I * a^2))/(2*w) +
        Fintype.card I * t) := by
  classical
  let E (X : Hist I S r) :=
    (total c r X)^2/(2*w) + total (fun L => f L - c L) r X
  have hE (X : Hist I S r) : 0 ≤ E X := by
    refine add_nonneg (div_nonneg (sq_nonneg _) (by positivity)) ?_
    exact Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (hs _)
  have hbound (X : Many I S N r) :
      total f r (X (pick X)) ≤ w/2 + ∑ u, E (X u) := by
    refine le_trans ?_ (add_le_add (le_refl (w/2))
      (Finset.single_le_sum (s := Finset.univ) (f := fun u => E (X u))
        (fun _ _ => hE _) (Finset.mem_univ (pick X))))
    dsimp only [E]
    rw [total_sub]
    have hh (z : ℝ) : z - w/2 ≤ z^2/(2*w) := by
      rw [le_div_iff₀ (by positivity : 0 < 2*w)]
      nlinarith [sq_nonneg (z-w)]
    linarith only [hh (total c r (X (pick X)))]
  apply (mean_mono hbound).trans
  rw [mean_add,mean_const,mean_sum]
  apply add_le_add (le_refl _)
  have e : mean E ≤
      (Fintype.card I * (v + Fintype.card I * a^2))/(2*w) + Fintype.card I * t := by
    unfold E
    rw [mean_add,mean_div_const]
    exact add_le_add
      (div_le_div_of_nonneg_right (square_total r f c hmono hc hs a v hmean hvar)
        (by positivity)) (sum_mean_le r _ _ htail)
  exact (Finset.sum_le_sum (s := Finset.univ) fun u _ => (mean_eval u E).trans_le e).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])

omit [Nonempty I] [Nonempty S] [Fintype I] [DecidableEq I] in
theorem from_user [Nonempty S] (covers : List S → S → Prop)
    (N h r : ℕ) (A : ℝ)
    (hu : ∀ pick : Many (Fin (2^h)) S N r → Fin N,
      mean (fun X : Many (Fin (2^h)) S N r => total (instanceFraction covers) r (X (pick X))) ≤ A) :
    coverMax covers h h N r ≤ ENNReal.ofReal (A / 2^h) := by
  classical
  unfold coverMax
  rcases Nat.eq_zero_or_pos N with hN|hN
  · subst N; simp [average]
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have arg (X : Many (Fin (2^h)) S N r) : ∃ u : Fin N,
      (⨆ j, coveredFraction covers h h (List.ofFn (X j))) =
      coveredFraction covers h h (List.ofFn (X u)) :=
    (exists_eq_ciSup_of_finite
      (f := fun j => coveredFraction covers h h (List.ofFn (X j)))).imp fun _ hu => hu.symm
  choose u e using arg
  simp only [e]
  simp only [coveredFraction_eq_sum]
  rw [average_ofReal fun _ => div_nonneg
        (Finset.sum_nonneg fun _ _ => instanceFraction_nonneg _ _) (by positivity),mean_div_const]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hu u) (by positivity))

omit [Nonempty I] [Nonempty S] [Fintype I] [DecidableEq I] in
theorem coverMax_second [Nonempty S] (covers : List S → S → Prop)
    (hmono : ∀ L L' s, L ⊆ L' → covers L s → covers L' s) (N h r : ℕ)
    (c : List S → ℝ) (hc : ∀ L, 0 ≤ c L) (hs : ∀ L, c L ≤ instanceFraction covers L)
    (a v t w : ℝ) (hw : 0 < w)
    (hmean : ∀ i : Fin (2^h), instanceMean r (instanceFraction covers) i ≤ a)
    (hvar : ∀ i : Fin (2^h), instanceMean r (fun L => c L ^ 2) i ≤ v)
    (htail : ∀ i : Fin (2^h),
      instanceMean r (fun L => instanceFraction covers L - c L) i ≤ t) :
    coverMax covers h h N r ≤
    ENNReal.ofReal (w/2 + N * ((v / 2^h + a^2) / (2*w) + t)) := by
  classical
  have hx (pick : Many (Fin (2^h)) S N r → Fin N) :=
    maximum N r (instanceFraction covers) c
      (fun _ _ e => instanceFraction_mono hmono e) hc hs a v t (2^h*w)
      (by positivity) hmean hvar htail pick
  apply (from_user covers N h r _ hx).trans_eq
  congr 1
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

omit [Nonempty I] [Nonempty S] [Fintype I] [DecidableEq I] in
theorem coverMax_one [Nonempty S] (covers : List S → S → Prop)
    (h r : ℕ) (a : ℝ)
    (hmean : ∀ i : Fin (2^h), instanceMean r (instanceFraction covers) i ≤ a) :
    coverMax covers h h 1 r ≤ ENNReal.ofReal a := by
  apply (from_user covers 1 h r ((Fintype.card (Fin (2^h)) : ℝ)*a) ?_).trans_eq
  · simp only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    congr 1
    field_simp
  intro pick
  have e (X : Many (Fin (2^h)) S 1 r) : pick X = 0 := Subsingleton.elim _ _
  simp_rw [e]
  exact (mean_eval (0 : Fin 1) (total (I := Fin (2^h)) (instanceFraction covers) r)).trans_le
    (sum_mean_le r _ _ hmean)

end Graft.Second
end
end

