module
public import Graft.CorrectKeccak
public import Graft.CheckedProfiles

@[expose] public section

/-!
# Failure probabilities of the two counter searches

Every accepted value has the same number of preimages in the 256-bit
digest. Both rejection samplers accept a fraction of at least 2⁻²⁰.
Bernoulli's inequality bounds the chance of 2³² misses. We retain 1269
bits of this bound for a union over the two kinds of search contexts.
-/

noncomputable section
namespace Graft.Correct
open leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

def reject := ENNReal.ofReal (1 - 1/2^20)

theorem reject_bound {R A : Type} [Fintype R] [Fintype A] [Nonempty R]
    {d : R → Option A} {m : ℕ} (hd : Search.Balanced d m)
    (h : Fintype.card R ≤ m * Fintype.card A * 2^20) :
    prob (fun x => d x = none) ≤ reject := by
  let accept (x : R) := ∃ a, d x = some a ∧ True
  have e (x : R) : mark (accept x) + mark (d x = none) = 1 := by
    cases hx : d x <;> simp [accept,hx]
  have ht : prob accept + prob (fun x => d x = none) = 1 := by
    rw [prob,prob,← average_add]
    simp only [e,average_const]
  have hp : ENNReal.ofReal (1/2^20) ≤ prob accept := by
    rw [prob,show average (fun x => mark (accept x)) = _ from hd.test (fun _ => True)]
    simp only [Finset.filter_true,Finset.card_univ,← mul_div_assoc,mul_comm _ (m : ℝ≥0∞)]
    have hz : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
    have hl : (1:ℝ)/2^20 ≤ (m:ℝ)*Fintype.card A / Fintype.card R := by
      rw [div_le_div_iff₀ (by positivity) hz,one_mul]
      exact_mod_cast h
    simpa only [ENNReal.ofReal_div_of_pos hz,ENNReal.ofReal_mul (Nat.cast_nonneg m),
      ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hl
  rw [reject,ENNReal.ofReal_sub _ (by positivity),ENNReal.ofReal_one]
  exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((add_le_add_left hp _).trans_eq ht)

theorem reject_pow : reject ^ 2^32 ≤ (2:ℝ≥0∞)⁻¹ ^ 1269 := by
  let x : ℝ := 1/2^20
  have hx : 0 ≤ 1-x := by norm_num [x]
  have h2 : 2 ≤ (1+x)^(2^20 : ℕ) := by
    refine le_trans ?_ (one_add_mul_le_pow (a := x) (by norm_num [x]) _)
    norm_num [x]
  have hhalf : (1-x)^(2^20 : ℕ) ≤ 1/2 := by
    rw [le_div_iff₀ (by norm_num)]
    refine le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by norm_num [x]) (by norm_num [x])
  have hl : (1-x) ^ (2^32 : ℕ) ≤ (1/2 : ℝ)^1269 := by
    rw [show (2^32:ℕ) = 2^20 * 2^12 by decide,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hhalf _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide))
  rw [reject,← ENNReal.ofReal_pow hx]
  refine (ENNReal.ofReal_le_ofReal hl).trans_eq ?_
  rw [ENNReal.ofReal_pow (by norm_num),one_div,ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

theorem failure_bound {q : ℕ} (hq : 1 ≤ q) :
    2^832 * (2:ℝ≥0∞)⁻¹ ^ 1269 + 2^832 * (2:ℝ≥0∞)⁻¹ ^ 1269 ≤
      (q:ℝ≥0∞)^2 / 2^436 := by
  rw [← two_mul,← mul_assoc,← pow_succ',show 1269 = 833 + 436 by rfl,pow_add _ 833 436,
    ← mul_assoc,← mul_pow,ENNReal.mul_inv_cancel (by simp) (by simp),one_pow,one_mul,
    div_eq_mul_inv,ENNReal.inv_pow]
  exact le_mul_of_one_le_left' (one_le_pow₀ (by exact_mod_cast hq))

structure Bounds (p : Profile) : Prop extends Rpm.Parameters p where
  route : 2^256 ≤ challengeCopies p * Fintype.card (Challenge p) * 2^20
  chain : 2^256 ≤ wotsCopies p * Fintype.card (WotsWord p) * 2^20

set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

theorem bounds_p61 : Bounds p61 := by
  refine ⟨Rpm.parameters_p61,?_,?_⟩
  · rw [challengeCopies,card_challenge,word_card_p61]; decide +kernel
  · rw [wotsCopies,card_digits,wots_card_p61]; decide +kernel

theorem bounds_p62 : Bounds p62 := by
  refine ⟨Rpm.parameters_p62,?_,?_⟩
  · rw [challengeCopies,card_challenge,word_card_p62]; decide +kernel
  · rw [wotsCopies,card_digits,wots_card_p62]; decide +kernel

theorem bounds_p63 : Bounds p63 := by
  refine ⟨Rpm.parameters_p63,?_,?_⟩
  · rw [challengeCopies,card_challenge,word_card_p63]; decide +kernel
  · rw [wotsCopies,card_digits,wots_card_p63]; decide +kernel

theorem bounds_p64 : Bounds p64 := by
  refine ⟨Rpm.parameters_p64,?_,?_⟩
  · rw [challengeCopies,card_challenge,word_card_p64]; decide +kernel
  · rw [wotsCopies,card_digits,wots_card_p64]; decide +kernel

theorem bounds_p65 : Bounds p65 := by
  refine ⟨Rpm.parameters_p65,?_,?_⟩
  · rw [challengeCopies,card_challenge,word_card_p65]; decide +kernel
  · rw [wotsCopies,card_digits,wots_card_p65]; decide +kernel

theorem bounds_p67 : Bounds p67 := by
  refine ⟨Rpm.parameters_p67,?_,?_⟩
  · rw [challengeCopies,card_challenge,word_card_p67]; decide +kernel
  · rw [wotsCopies,card_digits,wots_card_p67]; decide +kernel

end Graft.Correct
end
end
