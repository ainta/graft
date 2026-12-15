module
public import Graft.RowTests
@[expose] public section

/-!
# Numerical semantics of the two count walks

The scales used in this file are real casts of positive natural numbers.
All row bounds and products are directed upwards. The alternative
large-count bound is the smallest of three weighted arithmetic means
that each dominate the geometric mean.
-/
open Graft.PathMean
namespace Graft.Lane
set_option exponentiation.threshold 1024

theorem up_spec (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ up a b * b := by
  have h := (Nat.div_le_iff_le_mul hb).mp (show (a+(b-1))/b ≤ up a b from le_rfl)
  omega

noncomputable section

def rv (f : ℕ → ℕ) (D : ℕ) : Vector := fun i => (f i : ℝ) / D
def rm (g : ℕ → ℕ → ℕ) (D : ℕ) : Matrix := fun i j => (g i j : ℝ) / D
def oneV (x : ℕ) : Vector := rv (v x) unitN
def twoM (x : ℕ) : Matrix := rm (m x) unitN

theorem unitR : 0 < (unitN:ℝ) := Nat.cast_pos.mpr unitN_pos

theorem up_real (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / ((b:ℝ)*unitN) ≤ (up a b : ℝ) / unitN := by
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ unitR.le
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb),← Nat.cast_mul]
  exact Nat.cast_le.mpr (up_spec a hb)

theorem mix_spec (a b : ℕ) :
    ((a:ℝ) / unitN) * ((b:ℝ) / unitN) ≤ ((Input.mix a b : ℝ) / unitN)^2 := by
  let c := Input.mix a b
  have hn : min (4*(a+b)) (min (a+16*b) (b+16*a)) ≤ c*8 := up_spec _ (by decide)
  have h : min (4*((a:ℝ)+b)) (min ((a:ℝ)+16*b) ((b:ℝ)+16*a)) ≤ (c:ℝ)*8 := by
    exact_mod_cast hn
  have x : (a:ℝ) * b ≤ (c:ℝ)^2 := by
    rcases min_le_iff.mp h with h|h
    · nlinarith [sq_nonneg ((a:ℝ)-b)]
    rcases min_le_iff.mp h with h|h
    · nlinarith [sq_nonneg ((a:ℝ)-16*b)]
    · nlinarith [sq_nonneg ((b:ℝ)-16*a)]
  rw [div_mul_div_comm,div_pow,sq (unitN:ℝ)]
  exact div_le_div_of_nonneg_right x (by positivity)

theorem cap_real (x : ℕ) : ((min x unitN : ℕ) : ℝ) / unitN =
    min ((x:ℝ) / unitN) 1 := by
  rw [Nat.cast_min,← min_div_div_right unitR.le,div_self unitR.ne']

variable {t n x : ℕ}

theorem out_v (ht : 2 ≤ t) (hu : t ≤ 64) (hx : GoodV x) (hn : n ≤ 92) :
    out1 t (oneV x) n = rv (v (walkV t x n)) (limit t n) := by
  induction n with
  | zero => simp [out1,oneV,walkV,limit]
  | succ n ih =>
    funext i
    rw [out1,oneAdd,ih (by omega),limit_succ]
    simp only [rv,walkV_eq ht hu hx hn,Nat.cast_add,Nat.cast_mul]
    ring

theorem out_m (ht : 2 ≤ t) (hu : t ≤ 64) (hx : GoodM x) (hn : n ≤ 92) :
    out2 t (twoM x) n = rm (m (walkM t x n)) (limit t n) := by
  induction n with
  | zero => simp [out2,twoM,walkM,limit]
  | succ n ih =>
    funext i j
    rw [out2,twoAdd,ih (by omega),limit_succ]
    simp only [rm,walkM_eq ht hu hx hn,Nat.cast_add,Nat.cast_mul]
    ring

theorem limit_real (t n : ℕ) : (limit t n:ℝ) = ((t^n:ℕ):ℝ)*unitN := by
  rw [limit,Nat.cast_mul,mul_comm]

theorem one_bound (ht : 2 ≤ t) (hu : t ≤ 64) (hx : GoodV x) (hn : n ≤ 92) :
    out1 t (oneV x) n 0 ≤ (up (v (walkV t x n) 0) (t^n):ℝ) / unitN := by
  rw [out_v ht hu hx hn,rv,limit_real]
  exact up_real _ (Nat.pow_pos (by omega))

theorem owner_bound (ht : 2 ≤ t) (hu : t ≤ 64) (hx : GoodV x) {y : ℕ} (hy : GoodM y)
    (hn : n ≤ 92) :
    ownerBound t n (oneV x) (twoM y) ≤
      (up ((t-1)*m (walkM t y n) 0 0 + v (walkV t x n) 0) (t^(n+1)):ℝ) / unitN := by
  rw [ownerBound,out_v ht hu hx hn,out_m ht hu hy hn,rv,rm,limit_real]
  apply le_trans _ (up_real _ (Nat.pow_pos (by omega : 0 < t)))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,pow_succ]
  exact le_of_eq (by ring)

end
end Graft.Lane

