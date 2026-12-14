module
public import Graft.ConcreteSecurity
@[expose] public section

/-!
# Sharper rates for the intermediate user counts

The exact number of accepted mixed-radix copies gives a term
at most 63/64 of the earlier 2^(-144) WOTS bound. With this
choice, six units of 2^(-146) cover the structural, setup, WOTS
and ideal-permutation error terms together. The remaining budget
is available for the graph coverage term.
-/
noncomputable section
namespace Graft.Rpm
open leanSphincs.Model ENNReal Codec
open scoped Classical

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024
variable {p : Profile} {n q r c k b : ℕ}

def Sharp (p : Profile) : Prop := wotsCopies p ≤ 63 * 2^106

theorem sharp_v1 : Sharp v1 := by
  rw [Sharp,wotsCopies,card_digits]
  decide +kernel

theorem sharp_short143 : Sharp short143 := by
  rw [Sharp,wotsCopies,card_digits]
  decide +kernel

theorem sharp_steady : Sharp steady := by
  rw [Sharp,wotsCopies,card_digits]
  decide +kernel

theorem sharp_eta (h : Sharp p) : eta p ≤ 63 * unitRate 150 := by
  have he : (wotsCopies p : ℝ≥0∞) ≤ 63 * 2^106 := by
    unfold Sharp at h
    exact_mod_cast h
  refine (ENNReal.div_le_div_right he (2^256)).trans ?_
  have hx : ENNReal.ofReal (63*(2:ℝ)^106 / 2^256) ≤ ENNReal.ofReal (63*(1/2^150)) :=
    ENNReal.ofReal_le_ofReal (by norm_num)
  simpa (disch := positivity) only [unitRate,ENNReal.ofReal_div_of_pos,
    ENNReal.ofReal_mul,ENNReal.ofReal_pow,ENNReal.ofReal_ofNat,ENNReal.ofReal_one] using hx

def sharpCap : ℝ≥0∞ :=
  2^40 * unitRate 256 + 2^40 * unitRate 192 +
    (1 + 2^80 * unitRate 136) * (2 * unitRate 146 + 63 * unitRate 150)

theorem sharp_total : setupCap + sharpCap + unitRate 151 ≤ 6 * unitRate 146 := by
  have h : ENNReal.ofReal (
      (2:ℝ)^80 * (1/2^256 + (1/2^136) * (2^46 * (1/2^146) + 2^22 * (1/2^128))) +
      (2^40 * (1/2^256) + 2^40 * (1/2^192) +
        (1 + 2^80 * (1/2^136)) * (2 * (1/2^146) + 63*(1/2^150))) + 1/2^151) ≤
      ENNReal.ofReal (6 * (1/2^146)) := ENNReal.ofReal_le_ofReal (by norm_num)
  simpa (disch := positivity) only [setupCap,sharpCap,unitRate,
    ENNReal.ofReal_add,ENNReal.ofReal_mul,ENNReal.ofReal_div_of_pos,
    ENNReal.ofReal_pow,ENNReal.ofReal_ofNat,ENNReal.ofReal_one] using h

theorem sharp_query (h : Parameters p) (he : Sharp p) (hn : n ≤ 2^40)
    (hc : maxCover p n r ≤ fraction200 (p.grind*c)) :
    queryRate p n r ≤ sharpCap + fraction200 c := by
  have hn' : (n:ℝ≥0∞) ≤ 2^40 := by exact_mod_cast hn
  rw [queryRate,sharpCap,prefixRate,h.width]
  refine add_le_add (add_le_add ?_ ?_) (tau_cover hc le_rfl)
  · exact add_le_add (mul_le_mul' hn' le_rfl) (mul_le_mul' hn' le_rfl)
  · exact mul_le_mul' (add_le_add le_rfl (mul_le_mul' (pairs_le hn) le_rfl))
      (add_le_add le_rfl (sharp_eta he))

theorem tier_total (h : Parameters p) (hn : n ≤ 2^30) (hq : 1 ≤ q) (hq' : q ≤ 2^143) :
    (total p n q q)^2 ≤ q * 2^358 := by
  apply squared_cost (a := 104) _ hq' (by decide)
  refine (total_le h _ _ _).trans ?_
  omega

theorem sharp_bound (h : Parameters p) (he : Sharp p) (hn : n ≤ 2^40) (hq : 1 ≤ q)
    (hc : maxCover p n r ≤ fraction200 (p.grind*c))
    (ht : (total p n q q)^2 ≤ q * 2^358) :
    bound p n r q q ≤ (q:ℝ≥0∞) * (6 * unitRate 146 + fraction200 c) := by
  have hq' : 1 ≤ (q:ℝ≥0∞) := by exact_mod_cast hq
  rw [bound,romBound]
  have h₁ : setupRate p n ≤ (q:ℝ≥0∞) * setupCap :=
    (setup_le h hn).trans (le_mul_of_one_le_left zero_le hq')
  refine (add_le_add (add_le_add h₁ (mul_le_mul_right (sharp_query h he hn hc) (q:ℝ≥0∞)))
    (loss_le ht)).trans ?_
  rw [← mul_add,← mul_add,← add_assoc,add_right_comm (setupCap + sharpCap)]
  exact mul_le_mul_right (add_le_add sharp_total le_rfl) _

def tierRoom (bits : ℕ) : ℕ := (2^(146-bits)-6)*2^54

theorem tier_rate (hb : b = 143 ∨ b = 140 ∨ b = 135) :
    6 * unitRate 146 + fraction200 (tierRoom b) ≤ (2:ℝ≥0∞)⁻¹ ^ b := by
  have h : (6:ℝ)*(1/2^146) + ((tierRoom b:ℕ):ℝ)/2^200 ≤ 1/2^b := by
    rcases hb with rfl|rfl|rfl <;> norm_num [tierRoom]
  rw [← ENNReal.inv_pow,← one_div]
  simpa (disch := positivity) only [unitRate,fraction200,
    ENNReal.ofReal_add,ENNReal.ofReal_mul,ENNReal.ofReal_div_of_pos,ENNReal.ofReal_pow,
    ENNReal.ofReal_ofNat,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h

theorem tier_security [Layout p] (h : Parameters p) (he : Sharp p)
    (hk : k ≤ 30) (hb : b = 143 ∨ b = 140 ∨ b = 135)
    (hc : ∀ n : ℕ, n ≤ 2^k → maxCover p n limit ≤ fraction200 (p.grind * tierRoom b)) :
    StronglyUnforgeable (scheme p) (2^k) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} b := by
  have := h.wots
  have := h.challenges
  intro n _ hn q hq a
  have hl : n ≤ 2^30 := hn.trans (Nat.pow_le_pow_right (by decide) hk)
  refine (many_bound (q := q) h.eth h.quota a).trans ?_
  rcases le_total q (2^b) with hu|hu
  · have hu' : q ≤ 2^143 := hu.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact (min_le_right _ _).trans
      ((sharp_bound h he (hl.trans (by decide)) hq (hc n hn) (tier_total h hl hq hu')).trans
        (mul_le_mul_right (tier_rate hb) _))
  · exact (min_le_left _ _).trans (big_budget hu)

end Graft.Rpm
end
end
