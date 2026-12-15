module
public import Graft.Constants

@[expose] public section

/-!
# Explicit rates valid through 2^40 users

We use the same conservative setup and noncoverage charges in both
modes. To bound the quadratic transfer, only budgets up to 2^bits are
needed. Every larger bound follows from probability at most one.
-/

noncomputable section
namespace Graft.Rpm

open ENNReal
open scoped Classical

variable {p : Profile} {n q r s k c u b : ℕ}

def setupCap : ℝ≥0∞ :=
  2^80 * (unitRate 256 + unitRate 152 *
    (2^46 * unitRate 162 + 2^23 * unitRate 128))

theorem pairs_le (h : n ≤ 2^40) : orderedPairs n ≤ 2^80 := by
  have h' : n * (n-1) ≤ 2^40 * 2^40 :=
    Nat.mul_le_mul h ((Nat.sub_le _ _).trans h)
  rw [← pow_add] at h'
  unfold orderedPairs
  exact_mod_cast h'

theorem setup_le (h : Parameters p) (hn : n ≤ 2^40) : setupRate p n ≤ setupCap := by
  have hsites : (sites p : ℝ≥0∞) ≤ 2^46 := by exact_mod_cast h.count
  have ha : (2:ℝ≥0∞)^p.a ≤ 2^23 := pow_le_pow_right₀ (by norm_num) h.upper
  have hw : (2:ℝ≥0∞)^128 ≤ Fintype.card (WotsWord p) := by exact_mod_cast h.words
  rw [setupRate,setupCap,pairRate,h.width]
  refine mul_le_mul' (pairs_le hn) (add_le_add le_rfl (mul_le_mul_right ?_ _))
  exact add_le_add (mul_le_mul' hsites le_rfl)
    (mul_le_mul' ha (ENNReal.div_le_div_left hw 1))

theorem total_le (h : Parameters p) (n q s : ℕ) :
    total p n q s ≤ n * 2^72 + (q + 2^72 * s) + 2^37 := by
  have he : (2:ℕ)^72 = 2^25 * 2^47 := by decide
  have he' : (2:ℕ)^37 = 2^25 * 2^12 := by decide
  rw [total,maxCall,he,he']
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left n (Nat.mul_le_mul_left _ h.key))
    (Nat.add_le_add_left (Nat.mul_le_mul_right s (Nat.mul_le_mul_left _ h.sign)) q))
    (Nat.mul_le_mul_left _ h.verifier)


set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000

/-- A common linear factor in the permutation transfer over all five games.
The constant part is at most 2^113, even counting all key generations.
Keep it separate until squaring. -/
theorem total_square (h : Parameters p) (hn : n ≤ 2^40) (hq : 1 ≤ q)
    (hu : q ≤ 2^159) (hs : s ≤ limit + q) :
    (total p n q s)^2 ≤ q * 2^309 := by
  have t : total p n q s ≤ 2^113 + q*2^73 := by
    refine (total_le h _ _ _).trans ?_
    unfold limit at hs
    omega
  refine (Nat.pow_le_pow_left t 2).trans ?_
  have hv := Nat.mul_le_mul_left q hu
  norm_num at hv ⊢
  nlinarith only [hv,hq]

set_option exponentiation.threshold 600 in
theorem loss_le {t : ℕ} (ht : t^2 ≤ q * 2^309) :
    loss t ≤ (q:ℝ≥0∞) * unitRate 200 := by
  have h : (t:ℝ)^2 / 2^509 ≤ (q:ℝ) * (1/2^200) := by
    calc
      _ ≤ ((q:ℝ) * 2^309) / 2^509 := by
        gcongr
        exact_mod_cast ht
      _ = _ := by rw [mul_div_assoc]; norm_num
  simpa (disch := positivity) only [loss,unitRate,
    ENNReal.ofReal_mul,ENNReal.ofReal_div_of_pos,ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow,ENNReal.ofReal_ofNat,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h


def queryCap (u w : ℕ) : ℝ≥0∞ :=
  (u:ℝ≥0∞) * unitRate 256 + u * unitRate 192 +
    (1 + 2^80 * unitRate 152) * (2 * unitRate 162 + (w:ℝ≥0∞) / 2^256)

theorem query_le (h : Parameters p) (hn : n ≤ 2^40) (hu : n ≤ u)
    (hc : maxCover p n r ≤ fraction200 k)
    (hk : (challengeCopies p * Fintype.card (Challenge p)) * k ≤ c * 2^256) :
    queryRate p n r ≤ queryCap u (wotsCopies p) + fraction200 c := by
  have hn' : (n:ℝ≥0∞) ≤ u := by exact_mod_cast hu
  rw [queryRate,queryCap,prefixRate,h.width]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact add_le_add (mul_le_mul' hn' le_rfl) (mul_le_mul' hn' le_rfl)
  · exact mul_le_mul' (add_le_add le_rfl (mul_le_mul' (pairs_le hn) le_rfl)) le_rfl
  refine (mul_le_mul_right hc (tau p)).trans ?_
  rw [tau,Profile.sampleBits,ite_eq_left h.eth]
  unfold fraction200
  have hx : (challengeCopies p:ℝ) * Fintype.card (Challenge p) / 2^256 *
      ((k:ℝ) / 2^200) ≤ (c:ℝ) / 2^200 := by
    have hh : (challengeCopies p:ℝ) * Fintype.card (Challenge p) * k ≤ (c:ℝ)*2^256 := by
      exact_mod_cast hk
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hh) (by positivity)
  simpa (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_div_of_pos,
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hx

/-- Exact integer test with denominator 2^408. The final unit of 2^-200
pays for the full permutation transfer. -/
def rateNum (u w c : ℕ) : ℕ :=
  2^80 * (2^152 + (2^46 * 2^94 + 2^23 * 2^128)) +
  (u * 2^152 + u * 2^216 + (2^152 + 2^80) * (2 * 2^94 + w)) + (c+1)*2^208

theorem rate_le {w : ℕ} (hr : rateNum u w c * 2^b ≤ 2^408) :
    setupCap + queryCap u w + fraction200 c + unitRate 200 ≤ (2:ℝ≥0∞)⁻¹^b := by
  have h : (rateNum u w c:ℝ) * 2^b ≤ 2^408 := by exact_mod_cast hr
  have hh : (2:ℝ)^80 * (1/2^256 + 1/2^152 * (2^46 * (1/2^162) + 2^23 * (1/2^128))) +
      ((u:ℝ) * (1/2^256) + u * (1/2^192) +
        (1 + 2^80 * (1/2^152)) * (2 * (1/2^162) + (w:ℝ)/2^256)) +
        (c:ℝ)/2^200 + 1/2^200 ≤ 1/2^b := by
    refine le_trans (b := (rateNum u w c:ℝ)/2^408) ?_ ?_
    · unfold rateNum
      push_cast
      apply le_of_eq
      ring
    · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact h
  rw [← ENNReal.inv_pow,← one_div]
  simpa (disch := positivity) only [setupCap,queryCap,unitRate,fraction200,
    ENNReal.ofReal_add,ENNReal.ofReal_mul,ENNReal.ofReal_div_of_pos,ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow,ENNReal.ofReal_ofNat,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hh

theorem bound_le (h : Parameters p) (hn : n ≤ 2^40) (hnu : n ≤ u) (hq : 1 ≤ q)
    (hc : maxCover p n r ≤ fraction200 k)
    (hk : (challengeCopies p * Fintype.card (Challenge p)) * k ≤ c * 2^256)
    (hr : rateNum u (wotsCopies p) c * 2^b ≤ 2^408)
    (ht : (total p n q s)^2 ≤ q * 2^309) :
    bound p n r q s ≤ (q:ℝ≥0∞) * (2:ℝ≥0∞)⁻¹^b := by
  have hq' : 1 ≤ (q:ℝ≥0∞) := by exact_mod_cast hq
  rw [bound,romBound]
  have h₁ : setupRate p n ≤ (q:ℝ≥0∞) * setupCap :=
    (setup_le h hn).trans (le_mul_of_one_le_left zero_le hq')
  refine (add_le_add (add_le_add h₁ (mul_le_mul_right (query_le h hn hnu hc hk) (q:ℝ≥0∞)))
    (loss_le ht)).trans ?_
  rw [← mul_add,← mul_add,← add_assoc]
  exact mul_le_mul_right (rate_le hr) _

end Graft.Rpm
end
end
