module
public import Graft.CoverLevels
public import Graft.CoverageSpec

@[expose] public section

/-!
# Integer upper bounds for the binomial graph occupancy probabilities

The weights use the upstream bound
  exp(1/64) ≥ 8321/8192
with a common exponent determined by L. All divisions round upward
on the same 336-bit scale as the conditional moment bounds.
-/

namespace Graft.Second
open leanSphincs.MultiUser.Cover

def levelScale : ℕ := 2^336

def roundRatio (a b : ℕ) : ℕ := (a * levelScale + b - 1) / b

def steps (h r L : ℕ) : ℕ := 64 * (r-L) / 2^h

def levelP (h r L j : ℕ) :=
  roundRatio (r^j * 8192^(steps h r L))
    ((2^h)^j * j.factorial * 8321^(steps h r L))

def levelT (h r L : ℕ) :=
  roundRatio (r^(L+1) * ((L+2) * 2^h))
    ((2^h)^(L+1) * (L+1).factorial * ((L+2) * 2^h - r))

theorem roundRatio_bound (a b : ℕ) (hb : 0 < b) :
    a * levelScale ≤ roundRatio a b * b := by
  unfold roundRatio
  rw [mul_comm _ b]
  have he := Nat.div_add_mod (a * levelScale + b - 1) b
  have hm := Nat.mod_lt (a * levelScale + b - 1) hb
  omega

theorem scale_pos : 0 < levelScale := by decide +kernel

noncomputable def scaled (x : ℕ) := (x : ℝ) / levelScale

theorem ratio_le (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ scaled (roundRatio a b) := by
  have hs : (0:ℝ) < (levelScale : ℝ) := Nat.cast_pos.mpr scale_pos
  rw [scaled,div_le_div_iff₀ (by positivity) hs]
  exact_mod_cast roundRatio_bound a b hb

theorem steps_le (h r L j : ℕ) (hj : j ≤ L) :
    (steps h r L : ℝ) / 64 ≤ ((r-j : ℕ) : ℝ) / (2^h : ℕ) := by
  have hn : steps h r L * 2^h ≤ (r-j) * 64 := by
    unfold steps
    refine (Nat.div_mul_le_self _ _).trans ?_
    rw [mul_comm _ 64]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hj _)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  exact_mod_cast hn

theorem levelP_bound (h r L j : ℕ) (hj : j ≤ L) :
    binomialWeight (2^h) r j ≤ scaled (levelP h r L j) := by
  apply (binomialWeight_le (M := 2^h) (by positivity) r j).trans
  apply (mul_le_mul_of_nonneg_left (exp_neg_le_inv_expLo_pow (steps_le h r L j hj))
    (by positivity)).trans
  unfold levelP
  refine le_trans ?_ (ratio_le _ _ (by positivity))
  have hl : (expLo : ℝ) = 8321 / 8192 := by norm_num [expLo]
  rw [hl]
  push_cast
  rw [div_pow,div_pow,inv_div]
  exact le_of_eq (by ring)

theorem levelT_bound (h r L : ℕ) (hx : r < (L+2) * 2^h) :
    ∑ j ∈ Finset.Ico (L+1) (r+1), binomialWeight (2^h) r j ≤ scaled (levelT h r L) := by
  refine (sum_binomialWeight_le_tailWeight h r L hx).trans ?_
  unfold levelT
  refine le_trans ?_ (ratio_le _ _ (Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt hx)))
  have h1 : (r:ℝ) < ((L:ℝ)+2)*2^h := by exact_mod_cast hx
  have h2 : 0 < (L:ℝ)+2-(r:ℝ)/2^h := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr h1)
  have h3 : 0 < ((L:ℝ)+2)*2^h - r := sub_pos.mpr h1
  rw [tailWeight]
  simp only [Nat.cast_mul,Nat.cast_sub hx.le]
  push_cast
  rw [div_pow]
  exact le_of_eq (by field_simp)

end Graft.Second
end
