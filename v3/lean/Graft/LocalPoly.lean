module
public import Graft.LocalMoments

@[expose] public section

/-!
# Bivariate generating functions in a single integer

The digit at index e+32e counts pairs of words of degree e. The stride
32 exceeds the maximum degree. The base 2^24 exceeds the number of pairs
of unrestricted words, so there is no carry between coefficients.
-/

namespace Graft.Local
open scoped Classical

def base : ℕ := 2^24
def digit (P e : ℕ) : ℕ := (P / base^e) % base

/-- Geometric sum at a positive integer base greater than one. -/
def geo (B c : ℕ) : ℕ := (B^(c+1) - 1) / (B-1)
def P (c : ℕ) : ℕ := geo base c
def Q (c : ℕ) : ℕ := P c * geo (base^32) c

def polyOne (c m : ℕ) : ℕ :=
  if m = c then P c else base^(m+1)

def polyTwo (c m : ℕ) : ℕ :=
  if m = c then Q c else Q (m+1) - Q m

theorem geo_sum (B c : ℕ) (hb : 1 < B) :
    (∑ i ∈ Finset.range (c+1), B^i) = geo B c := by
  have h := geom_sum_mul_add (B-1) (c+1)
  rw [Nat.sub_add_cancel hb.le] at h
  unfold geo
  rw [← h,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

theorem P_eq (c : ℕ) :
    (∑ i : Fin (c+1), base^i.val) = P c := by
  rw [Fin.sum_univ_eq_sum_range (fun x => base^x),geo_sum _ _ (by decide),P]

theorem geo_cut (B c m : ℕ) (hb : 1 < B) (hm : m ≤ c) :
    (∑ i : Fin (c+1), if i.val ≤ m then B^i.val else 0) = geo B m := by
  rw [Fin.sum_univ_eq_sum_range (fun x => if x ≤ m then B^x else 0),
    ← Finset.sum_filter,← geo_sum _ _ hb]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

theorem polyOne_eq {c : ℕ} (m : Fin (c+1)) :
    (∑ i : Fin (c+1), if boundary i m then base^i.val else 0) =
       polyOne c m.val := by
  by_cases h : m.val = c
  · simp [boundary,polyOne,h,P_eq]
  · let y : Fin (c+1) := ⟨m.val+1,by omega⟩
    have hs (i : Fin (c+1)) : boundary i m ↔ i = y := by
      rw [Fin.ext_iff]
      exact (or_iff_right h).trans eq_comm
    simp [hs,polyOne,h,y]

theorem Q_cut (c m : ℕ) (hm : m ≤ c) :
    (∑ u : Fin (c+1) × Fin (c+1),
      if (max u.1 u.2).val ≤ m then base^(u.1.val+32*u.2.val) else 0) = Q m := by
  unfold Q P
  rw [← geo_cut base c m (by decide) hm,← geo_cut (base^32) c m (by decide) hm,
    Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add,← pow_mul]
  by_cases hi : i.val ≤ m <;> by_cases hj : j.val ≤ m <;>
    simp [Fin.val_max,max_le_iff,hi,hj]

theorem polyTwo_eq {c : ℕ} (m : Fin (c+1)) :
    (∑ u : Fin (c+1) × Fin (c+1),
      if boundary (max u.1 u.2) m then base^(u.1.val+32*u.2.val) else 0) =
       polyTwo c m.val := by
  unfold polyTwo
  split
  · next h =>
    rw [← Q_cut c c le_rfl]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [boundary,h,Nat.le_of_lt_succ (max u.1 u.2).isLt,true_or,ite_true]
  · next h =>
    rw [← Q_cut c _ (by omega),← Q_cut c _ (by omega)]
    refine Nat.eq_sub_of_add_eq ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases he : (max u.1 u.2).val ≤ m.val
    · have hn : m.val + 1 ≠ (max u.1 u.2).val := by omega
      simp only [boundary,h,hn,he,he.trans (Nat.le_succ _),or_self,ite_false,ite_true,zero_add]
    · by_cases he' : m.val+1 = (max u.1 u.2).val
      · simp only [boundary,h,he',he,or_true,ite_true,ite_false,le_refl,add_zero]
      · have hn : ¬(max u.1 u.2).val ≤ m.val + 1 := by omega
        simp only [boundary,h,he,he',hn,or_self,ite_false,add_zero]

theorem select_digit {I : Type} [Fintype I] [DecidableEq I]
    {F : I → Type} [∀ i, Fintype (F i)]
    (ok : ∀ i, F i → Prop) (cost : ∀ i, F i → ℕ)
    (target : ℕ) (hb : Fintype.card ((i : I) → F i) < base) :
    Fintype.card {a : (i : I) → {x : F i // ok i x} //
      ∑ i, cost i (a i).val = target} =
    digit (∏ i, ∑ u : F i, if ok i u then base^(cost i u) else 0) target := by
  let A := fun i => {x : F i // ok i x}
  let f := fun a : (i : I) → A i => ∑ i, cost i (a i).val
  have h : Fintype.card ((i : I) → A i) < base := by
    refine lt_of_le_of_lt ?_ hb
    rw [Fintype.card_pi,Fintype.card_pi]
    exact Finset.prod_le_prod fun i _ => Fintype.card_subtype_le _
  rw [count_digit f target base h]
  have he (i : I) :
      (∑ u : F i, if ok i u then base^(cost i u) else 0) =
      ∑ u : A i, base^(cost i u.val) := by
    rw [← Finset.sum_filter,Finset.sum_subtype _ (p := ok i) (by simp)]
  simp only [he,Fintype.prod_sum,Finset.prod_pow_eq_pow_sum,digit,f]

end Graft.Local
end
