module
public import Graft.Security

@[expose] public section

/-!
# Profile inequalities used in the GP5 numerical proof

The only coverage input to the numerical argument is the single rational
inequality on the expected maximum covered fraction. The rejection rates
below follow directly from the integer cutoffs used by the decoders.
-/

noncomputable section
namespace Graft.Rpm
open ENNReal Codec
open scoped Classical

def limit := 33_981_680

structure Parameters (p : Profile) : Prop where
  eth : p.eth
  width : p.bits = 162
  count : sites p ≤ 2^46
  upper : p.a ≤ 23
  verifier : p.verifyCalls ≤ 2^12
  words : 2^128 ≤ Fintype.card (WotsWord p)
  digits : 2^159 ≤ Fintype.card (WotsDigits p)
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

def fraction200 (k : ℕ) := ENNReal.ofReal ((k:ℝ)/2^200)

end Graft.Rpm
end
end
