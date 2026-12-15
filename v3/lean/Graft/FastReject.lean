module
public import Graft.CorrectContexts
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
/-!
# Tail estimate for a uniform permutation

For distinct single-block inputs, the exact sampling-without-replacement
lemma bounds the probability of a prefix of misses by the corresponding
power for independent trials. Use the exact acceptance density in the
exponent. Natural-number inequalities suffice at instantiation time.
-/
noncomputable section
namespace Graft.Fast
open leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

def tries (hits space b k : ℕ) : Prop := b * 69315 * space ≤ k * hits * 100000

theorem decay {hits space b k : ℕ} (hs : 0 < space)
    (ht : tries hits space b k) :
    ENNReal.ofReal (1 - (hits:ℝ)/space) ^ k ≤ (2:ℝ≥0∞)⁻¹ ^ b := by
  let x := (hits:ℝ)/space
  have hx : ENNReal.ofReal (1-x) ≤ ENNReal.ofReal (Real.exp (-x)) :=
    ENNReal.ofReal_le_ofReal (by simpa only [sub_eq_neg_add] using Real.add_one_le_exp (-x))
  have hn : (b:ℝ)*Real.log 2 ≤ (k:ℝ)*x := by
    have hlog : Real.log 2 ≤ (69315:ℝ)/100000 := Real.log_two_lt_d9.le.trans (by norm_num)
    refine le_trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg b)) ?_
    unfold x
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by norm_num) (by positivity)]
    unfold tries at ht
    exact_mod_cast ht
  have hpow : Real.exp (-x) ^ k ≤ ((2:ℝ)⁻¹)^b := by
    rw [← Real.exp_nat_mul,mul_neg,inv_pow,← Real.exp_log (by norm_num : (0:ℝ)<2),
      ← Real.exp_nat_mul,← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg hn)
  refine (pow_le_pow_left' hx k).trans ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le]
  refine (ENNReal.ofReal_le_ofReal hpow).trans_eq ?_
  rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

theorem balanced_tail {R A : Type} [Fintype R] [Fintype A] [Nonempty R]
    {d : R → Option A} {m b k : ℕ} (hd : Search.Balanced d m)
    (h : tries (m*Fintype.card A) (Fintype.card R) b k) :
    prob (fun x => d x = none) ^ k ≤ (2:ℝ≥0∞)⁻¹ ^ b := by
  let accept (x : R) := ∃ a, d x = some a ∧ True
  have e (x : R) : mark (accept x) + mark (d x = none) = 1 := by
    cases hx : d x <;> simp [accept,hx]
  have ht : prob accept + prob (fun x => d x = none) = 1 := by
    rw [prob,prob,← average_add]
    simp only [e,average_const]
  have hp : ENNReal.ofReal ((↑(m*Fintype.card A):ℝ)/Fintype.card R) ≤ prob accept := by
    rw [prob,show average (fun x => mark (accept x)) = _ from hd.test (fun _ => True)]
    have hz : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
    simp only [Finset.filter_true,Finset.card_univ,← mul_div_assoc,mul_comm _ (m : ℝ≥0∞),
      ENNReal.ofReal_div_of_pos hz,ENNReal.ofReal_natCast,Nat.cast_mul,ENNReal.ofReal_mul (Nat.cast_nonneg m),le_refl]
  refine le_trans (pow_le_pow_left' ?_ k) (decay Fintype.card_pos h)
  rw [ENNReal.ofReal_sub _ (by positivity),ENNReal.ofReal_one]
  exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((add_le_add_left hp _).trans_eq ht)

end Graft.Fast
end
end

