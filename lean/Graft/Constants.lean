module
public import Graft.Security

@[expose] public section

/-!
# Profile inequalities used in the GP3 numerical proof

The only coverage input to the numerical argument is the single rational
inequality on the expected maximum covered fraction. The rejection rates
below follow directly from the integer cutoffs used by the decoders.
-/

noncomputable section
namespace Graft.Rpm
open ENNReal Codec
open scoped Classical

def limit := 32_610_000

structure Parameters (p : Profile) : Prop where
  eth : p.eth
  width : p.bits = 146
  count : sites p ≤ 2^46
  upper : p.a ≤ 22
  verifier : p.verifyCalls ≤ 2^12
  words : 2^128 ≤ Fintype.card (WotsWord p)
  digits : 2^144 ≤ Fintype.card (WotsDigits p)
  choices : 0 < Fintype.card (Word p)

variable {p : Profile} {n q r k c : ℕ}

set_option exponentiation.threshold 512 in
theorem Parameters.quota (h : Parameters p) : limit ≤ 2^(8*p.msgBytes) := by
  rw [Profile.msgBytes,ite_eq_left h.eth]
  decide

theorem Parameters.wots (h : Parameters p) : Nonempty (WotsWord p) :=
  Fintype.card_pos_iff.mp ((by decide : 0 < 2^128).trans_le h.words)

theorem Parameters.challenges (h : Parameters p) : Nonempty (Challenge p) := by
  have : Nonempty (Word p) := Fintype.card_pos_iff.mp h.choices
  infer_instance

theorem Parameters.key (h : Parameters p) : p.keyCalls ≤ 2^47 := by
  have := h.count
  unfold Profile.keyCalls
  omega

theorem Parameters.sign (h : Parameters p) : p.signCalls ≤ 2^47 := by
  have := h.count
  have := p.pre_le
  unfold Profile.signCalls
  omega

theorem Parameters.eta_le (h : Parameters p) : eta p ≤ unitRate 144 := by
  have hd := h.digits
  have hc : wotsCopies p ≤ 2^112 := by
    rw [wotsCopies,Nat.div_le_iff_le_mul ((by decide : 0 < 2^144).trans_le hd)]
    omega
  have he : (wotsCopies p : ℝ≥0∞) ≤ 2^112 := by exact_mod_cast hc
  refine (ENNReal.div_le_div_right he (2^256)).trans ?_
  have hx : ENNReal.ofReal ((2:ℝ)^112 / 2^256) ≤ ENNReal.ofReal (1/2^144) :=
    ENNReal.ofReal_le_ofReal (by norm_num)
  simpa (disch := positivity) only [unitRate,ENNReal.ofReal_div_of_pos,
    ENNReal.ofReal_pow,ENNReal.ofReal_ofNat,ENNReal.ofReal_one] using hx

theorem tau_mul (p : Profile) : tau p * (p.grind : ℝ≥0∞) ≤ 1 := by
  have hc : challengeCopies p * Fintype.card (Challenge p) * p.grind ≤ 2^p.sampleBits := by
    rw [mul_assoc,mul_comm _ p.grind]
    exact Nat.div_mul_le_self _ _
  have hz : (2:ℝ≥0∞)^p.sampleBits ≠ 0 := by positivity
  have ht : (2:ℝ≥0∞)^p.sampleBits ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  rw [tau,div_eq_mul_inv,mul_right_comm _ _ (p.grind : ℝ≥0∞),
    ← div_eq_mul_inv,ENNReal.div_le_iff hz ht,one_mul]
  exact_mod_cast hc

def fraction200 (k : ℕ) := ENNReal.ofReal ((k:ℝ)/2^200)

theorem tau_cover (hc : maxCover p n r ≤ fraction200 k) (hk : k ≤ p.grind * c) :
    tau p * maxCover p n r ≤ fraction200 c := by
  have h : fraction200 k ≤ (p.grind : ℝ≥0∞) * fraction200 c := by
    unfold fraction200
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← mul_div_assoc]
    apply ENNReal.ofReal_le_ofReal
    gcongr
    exact_mod_cast hk
  refine (mul_le_mul_right (hc.trans h) (tau p)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left zero_le (tau_mul p)

end Graft.Rpm
end
end
