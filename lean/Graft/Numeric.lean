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

variable {p : Profile} {n q r s k c : ℕ}

def setupCap : ℝ≥0∞ :=
  2^80 * (unitRate 256 + unitRate 136 *
    (2^46 * unitRate 146 + 2^22 * unitRate 128))

def queryCap : ℝ≥0∞ :=
  2^40 * unitRate 256 + 2^40 * unitRate 192 +
    (1 + 2^80 * unitRate 136) * (2 * unitRate 146 + unitRate 144)

theorem pairs_le (h : n ≤ 2^40) : orderedPairs n ≤ 2^80 := by
  have h' : n * (n-1) ≤ 2^40 * 2^40 :=
    Nat.mul_le_mul h ((Nat.sub_le _ _).trans h)
  rw [← pow_add] at h'
  unfold orderedPairs
  exact_mod_cast h'

theorem setup_le (h : Parameters p) (hn : n ≤ 2^40) : setupRate p n ≤ setupCap := by
  have hsites : (sites p : ℝ≥0∞) ≤ 2^46 := by exact_mod_cast h.count
  have ha : (2:ℝ≥0∞)^p.a ≤ 2^22 := pow_le_pow_right₀ (by norm_num) h.upper
  have hw : (2:ℝ≥0∞)^128 ≤ Fintype.card (WotsWord p) := by exact_mod_cast h.words
  rw [setupRate,setupCap,pairRate,h.width]
  refine mul_le_mul' (pairs_le hn) (add_le_add le_rfl (mul_le_mul_right ?_ _))
  exact add_le_add (mul_le_mul' hsites le_rfl)
    (mul_le_mul' ha (ENNReal.div_le_div_left hw 1))

theorem query_le (h : Parameters p) (hn : n ≤ 2^40)
    (hc : maxCover p n r ≤ fraction200 k) (hk : k ≤ p.grind * c) :
    queryRate p n r ≤ queryCap + fraction200 c := by
  have hn' : (n:ℝ≥0∞) ≤ 2^40 := by exact_mod_cast hn
  rw [queryRate,queryCap,prefixRate,h.width]
  refine add_le_add (add_le_add ?_ ?_) (tau_cover hc hk)
  · exact add_le_add (mul_le_mul' hn' le_rfl) (mul_le_mul' hn' le_rfl)
  · exact mul_le_mul' (add_le_add le_rfl (mul_le_mul' (pairs_le hn) le_rfl))
      (add_le_add le_rfl h.eta_le)

set_option maxHeartbeats 1200000 in
theorem combined_cap : setupCap + queryCap ≤ 7 * unitRate 146 := by
  have h : ENNReal.ofReal (
      (2:ℝ)^80 * (1/2^256 + (1/2^136) * (2^46 * (1/2^146) + 2^22 * (1/2^128))) +
      (2^40 * (1/2^256) + 2^40 * (1/2^192) +
        (1 + 2^80 * (1/2^136)) * (2 * (1/2^146) + (1/2^144)))) ≤
      ENNReal.ofReal (7 * (1/2^146)) := ENNReal.ofReal_le_ofReal (by norm_num)
  simpa (disch := positivity) only [setupCap,queryCap,unitRate,
    ENNReal.ofReal_add,ENNReal.ofReal_mul,ENNReal.ofReal_div_of_pos,
    ENNReal.ofReal_pow,ENNReal.ofReal_ofNat,ENNReal.ofReal_one] using h

theorem total_le (h : Parameters p) (n q s : ℕ) :
    total p n q s ≤ n * 2^72 + (q + 2^72 * s) + 2^37 := by
  have he : (2:ℕ)^72 = 2^25 * 2^47 := by decide
  have he' : (2:ℕ)^37 = 2^25 * 2^12 := by decide
  rw [total,maxCall,he,he']
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left n (Nat.mul_le_mul_left _ h.key))
    (Nat.add_le_add_left (Nat.mul_le_mul_right s (Nat.mul_le_mul_left _ h.sign)) q))
    (Nat.mul_le_mul_left _ h.verifier)

set_option exponentiation.threshold 600 in
theorem squared_cost {b a t : ℕ} (ht : t ≤ 2^a * q)
    (hq : q ≤ 2^b) (ha : a * 2 + b ≤ 358) : t^2 ≤ q * 2^358 := by
  calc
    t^2 ≤ (2^a*q)^2 := Nat.pow_le_pow_left ht _
    _ = q * (2^(a*2) * q) := by rw [pow_mul]; ring
    _ ≤ q * (2^(a*2) * 2^b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)
    _ ≤ q * 2^358 := by
      rw [← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha)

theorem total_single (h : Parameters p) (hq : 1 ≤ q) (hq' : q ≤ 2^143) :
    (total p 1 q limit)^2 ≤ q * 2^358 := by
  apply squared_cost (a := 99) _ hq' (by decide)
  refine (total_le h _ _ _).trans ?_
  unfold limit
  omega

theorem total_many (h : Parameters p) (hn : n ≤ 2^40) (hq : 1 ≤ q) (hq' : q ≤ 2^130) :
    (total p n q q)^2 ≤ q * 2^358 := by
  apply squared_cost (a := 114) _ hq' (by decide)
  refine (total_le h _ _ _).trans ?_
  omega

set_option exponentiation.threshold 600 in
theorem loss_le {t : ℕ} (ht : t^2 ≤ q * 2^358) :
    loss t ≤ (q:ℝ≥0∞) * unitRate 151 := by
  have h : (t:ℝ)^2 / 2^509 ≤ (q:ℝ) * (1/2^151) := by
    calc
      _ ≤ ((q:ℝ) * 2^358) / 2^509 := by
        gcongr
        exact_mod_cast ht
      _ = _ := by rw [mul_div_assoc]; norm_num
  simpa (disch := positivity) only [loss,unitRate,
    ENNReal.ofReal_mul,ENNReal.ofReal_div_of_pos,ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow,ENNReal.ofReal_ofNat,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h

theorem bound_le (h : Parameters p) (hn : n ≤ 2^40) (hq : 1 ≤ q)
    (hc : maxCover p n r ≤ fraction200 k) (hk : k ≤ p.grind * c)
    (ht : (total p n q s)^2 ≤ q * 2^358) :
    bound p n r q s ≤ (q:ℝ≥0∞) * (7 * unitRate 146 + fraction200 c + unitRate 151) := by
  have hq' : 1 ≤ (q:ℝ≥0∞) := by exact_mod_cast hq
  rw [bound,romBound,mul_add]
  refine add_le_add ?_ (loss_le ht)
  calc
    _ ≤ q * setupCap + q * (queryCap + fraction200 c) := by
      refine add_le_add ?_ (mul_le_mul_right (query_le h hn hc hk) _)
      exact (setup_le h hn).trans (le_mul_of_one_le_left zero_le hq')
    _ = (q:ℝ≥0∞) * (setupCap + queryCap + fraction200 c) := by
      rw [← mul_add,add_assoc]
    _ ≤ _ := mul_le_mul_right (add_le_add combined_cap le_rfl) _

end Graft.Rpm
end
end
