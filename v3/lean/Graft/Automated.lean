module
public import Graft.Numeric

@[expose] public section

/-!
# The Automated targets from finite coverage inequalities

Both theorems use the official `StronglyUnforgeable` predicate. They
specialize the complete reduction to 33,981,680 requests for the final
target and retain one explicit finite coverage inequality each.
-/

noncomputable section
namespace Graft.Rpm
open leanSphincs.Model ENNReal Codec
open scoped Classical

variable {p : Profile} [Layout p] {k q bits : ℕ}

theorem big_budget (hq : 2^bits ≤ q) :
    1 ≤ (q:ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ bits := by
  have h : (2:ℝ≥0∞)^bits ≤ (q:ℝ≥0∞) := by exact_mod_cast hq
  rw [← ENNReal.inv_pow]
  exact (ENNReal.mul_inv_cancel (a := (2:ℝ≥0∞)^bits) (by positivity)
    (ENNReal.pow_ne_top (by simp))).symm.le.trans (mul_le_mul' h le_rfl)


set_option exponentiation.threshold 1024

theorem automated_single (h : Parameters p) {c : ℕ}
    (hc : maxCover p 1 limit ≤ fraction200 k)
    (hk : (challengeCopies p * Fintype.card (Challenge p)) * k ≤ c * 2^256)
    (hr : rateNum 1 (wotsCopies p) c * 2^159 ≤ 2^408) :
    StronglyUnforgeable (scheme p) 1 [({.signTarget},33_981_680)]
      {.direct,.verifier} 159 := by
  have := h.wots
  have := h.challenges
  intro n hn hn' q hq a
  obtain rfl : n = 1 := le_antisymm hn' hn
  refine (single_bound (q := q) h.eth h.quota a).trans ?_
  rcases le_total q (2^159) with hu|hu
  · exact (min_le_right _ _).trans
      (bound_le h (by decide) le_rfl hq hc hk hr
        (total_square h (by decide) hq hu (Nat.le_add_right _ _)))
  · exact (min_le_left _ _).trans (big_budget hu)

theorem automated_many (h : Parameters p) {u c : ℕ}
    (hpop : u ≤ 40) (hbits : bits ≤ 159)
    (hc : ∀ n : ℕ, n ≤ 2^u → maxCover p n limit ≤ fraction200 k)
    (hk : (challengeCopies p * Fintype.card (Challenge p)) * k ≤ c * 2^256)
    (hr : rateNum (2^u) (wotsCopies p) c * 2^bits ≤ 2^408) :
    StronglyUnforgeable (scheme p) (2^u) [({.signTarget},33_981_680)]
      {.direct,.sign,.verifier} bits := by
  have := h.wots
  have := h.challenges
  intro n hn hn' q hq a
  have hl := hn'.trans (Nat.pow_le_pow_right (by decide) hpop)
  refine (many_bound (q := q) h.eth h.quota a).trans ?_
  rcases le_total q (2^bits) with hu|hu
  · exact (min_le_right _ _).trans
      (bound_le h hl hn' hq (hc n hn') hk hr (total_square h hl hq
        (hu.trans (Nat.pow_le_pow_right (by decide) hbits)) (Nat.le_add_left _ _)))
  · exact (min_le_left _ _).trans (big_budget hu)

end Graft.Rpm
end
end
