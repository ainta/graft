module
public import Graft.Numeric

@[expose] public section

/-!
# The Automated targets from finite coverage inequalities

Both theorems use the official `StronglyUnforgeable` predicate. They
specialize the complete reduction to 32,610,000 requests for the final
target and retain one explicit finite coverage inequality each.
-/

noncomputable section
namespace Graft.Rpm
open leanSphincs.Model ENNReal
open scoped Classical

variable {p : Profile} [Layout p] {k q bits : ℕ}

theorem big_budget (hq : 2^bits ≤ q) :
    1 ≤ (q:ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ bits := by
  have h : (2:ℝ≥0∞)^bits ≤ (q:ℝ≥0∞) := by exact_mod_cast hq
  rw [← ENNReal.inv_pow]
  exact (ENNReal.mul_inv_cancel (a := (2:ℝ≥0∞)^bits) (by positivity)
    (ENNReal.pow_ne_top (by simp))).symm.le.trans (mul_le_mul' h le_rfl)

theorem rate_single :
    7 * unitRate 146 + fraction200 (2^51) + unitRate 151 ≤ (2:ℝ≥0∞)⁻¹^143 := by
  have h : (7:ℝ) * (1/2^146) + (2^51 / 2^200) + 1/2^151 ≤ 1/2^143 := by norm_num
  rw [← ENNReal.inv_pow,← one_div]
  simpa (disch := positivity) only [unitRate,fraction200,Nat.cast_pow,Nat.cast_ofNat,
    ENNReal.ofReal_add,ENNReal.ofReal_mul,ENNReal.ofReal_div_of_pos,ENNReal.ofReal_pow,
    ENNReal.ofReal_ofNat,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h

theorem rate_many :
    7 * unitRate 146 + fraction200 (63*2^64) + unitRate 151 ≤ (2:ℝ≥0∞)⁻¹^130 := by
  have h : (7:ℝ) * (1/2^146) + (63*2^64 / 2^200) + 1/2^151 ≤ 1/2^130 := by norm_num
  rw [← ENNReal.inv_pow,← one_div]
  simpa (disch := positivity) only [unitRate,fraction200,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat, ENNReal.ofReal_add,ENNReal.ofReal_mul,ENNReal.ofReal_div_of_pos,
    ENNReal.ofReal_pow,ENNReal.ofReal_ofNat,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h

theorem automated_single (h : Parameters p)
    (hc : maxCover p 1 limit ≤ fraction200 k)
    (hk : k ≤ p.grind * 2^51) :
    StronglyUnforgeable (scheme p) 1 [({.signTarget},32_610_000)]
      {.direct,.verifier} 143 := by
  have := h.wots
  have := h.challenges
  intro n hn hn' q hq a
  obtain rfl : n = 1 := le_antisymm hn' hn
  refine (single_bound (q := q) h.eth h.quota a).trans ?_
  rcases le_total q (2^143) with hu|hu
  · exact (min_le_right _ _).trans
      ((bound_le h (by decide) hq hc hk (total_single h hq hu)).trans
        (mul_le_mul_right rate_single _))
  · exact (min_le_left _ _).trans (big_budget hu)

theorem automated_many (h : Parameters p)
    (hc : ∀ n : ℕ, 1 ≤ n → n ≤ 2^40 → maxCover p n limit ≤ fraction200 k)
    (hk : k ≤ p.grind * (63*2^64)) :
    StronglyUnforgeable (scheme p) (2^40) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 130 := by
  have := h.wots
  have := h.challenges
  intro n hn hn' q hq a
  refine (many_bound (q := q) h.eth h.quota a).trans ?_
  rcases le_total q (2^130) with hu|hu
  · exact (min_le_right _ _).trans
      ((bound_le h hn' hq (hc n hn hn') hk (total_many h hn' hq hu)).trans
        (mul_le_mul_right rate_many _))
  · exact (min_le_left _ _).trans (big_budget hu)

end Graft.Rpm
end
end
