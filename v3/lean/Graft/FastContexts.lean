module
public import Graft.FastReject
@[expose] public section
/-!
# Uniform signing guarantee for every context

Failure for one key and message implies a miss in one of at most
2^826 route contexts or 2^337 chain contexts. Each family receives
half the total probability budget. This bound permits arbitrary
adaptive choice of the prior queries, seed and message.
-/
noncomputable section
namespace Graft.Fast
open leanSphincs.MultiUser.Cover ENNReal Graft.Correct
open scoped Classical
set_option exponentiation.threshold 1024

structure Trials (p : Profile) (u v : ℕ) : Prop extends Rpm.Parameters p where
  routeFits : u ≤ 2^32
  chainFits : v ≤ 2^32
  routeHits : tries (challengeCopies p * Fintype.card (Challenge p)) (2^256) 987 u
  chainHits : tries (wotsCopies p * Fintype.card (WotsWord p)) (2^256) 498 v

variable {p : Profile} [Layout p] {u v : ℕ}
def quiet {X : Type} (f : Counter → Option X) (k : ℕ) :=
  ∀ c, c.val < k → f c = none

def slowR (u : ℕ) (x : RouteContext p) (π : Rpm.Pi) :=
  quiet (trialAt (Rpm.fixedTable π p) x.1 x.2.1 x.2.2) u
def slowW (v : ℕ) (x : ChainContext p) (π : Rpm.Pi) :=
  quiet (wotsAtHash (Rpm.fixedTable π p) x.1 x.2.1 x.2.2) v

def slow (p : Profile) [Layout p] (u v : ℕ) (π : Rpm.Pi) : Prop :=
  (∃ x : RouteContext p, slowR u x π) ∨ (∃ x : ChainContext p, slowW v x π)

theorem slowR_le (h : Trials p u v) (x : RouteContext p) :
    prob (slowR u x) ≤ (2:ℝ≥0∞)⁻¹ ^ 987 := by
  let src (i : Fin u) := (Input.trial x.1 x.2.1 x.2.2 (Fin.castLE h.routeFits i)).bytes
  have hi : Function.Injective src := by
    intro i j he
    exact Fin.ext (congrArg (fun c : Counter => c.val) (Input.trial.inj (Input.bytes_injective he)).2.2.2)
  have hs (i) : (src i).length < 136 := by
    simp only [src,Input.bytes,List.length_append,Address.header_length,Input.body,
      Bytes.label_length,Bytes.pack_length,Profile.width,h.width]
    rw [Profile.msgBytes,ite_eq_left h.eth]
    decide
  have hd : prob (fun z => decode p ((digestTrial h.eth).get z) = none) ^ u ≤
      (2:ℝ≥0∞)⁻¹ ^ 987 := by
    unfold prob
    rw [(digestTrial h.eth).uniform (fun t => mark (decode p t = none))]
    refine balanced_tail (decode_balanced p) ?_
    rw [Fintype.card_fin,Profile.sampleBits,ite_eq_left h.eth]
    exact h.routeHits
  refine le_trans (prob_mono ?_) ((k_miss_all src hi hs
    (fun z => decode p ((digestTrial h.eth).get z) = none)).trans hd)
  intro π hn c
  exact (trial_eq h.eth π x _).symm.trans (hn (Fin.castLE h.routeFits c) c.isLt)

theorem slowW_le (h : Trials p u v) (x : ChainContext p) :
    prob (slowW v x) ≤ (2:ℝ≥0∞)⁻¹ ^ 498 := by
  let src (i : Fin v) := (Input.encode x.1 x.2.1 x.2.2 (Fin.castLE h.chainFits i)).bytes
  have hi : Function.Injective src := by
    intro i j he
    exact Fin.ext (congrArg (fun c : Counter => c.val) (Input.encode.inj (Input.bytes_injective he)).2.2.2)
  have hs (i) : (src i).length < 136 := by
    simp only [src,Input.bytes,List.length_append,Address.header_length,Input.body,
      Bytes.label_length,Bytes.pack_length,Profile.width,h.width]
    decide
  have hd : prob (fun z => decodeW p z = none) ^ v ≤ (2:ℝ≥0∞)⁻¹ ^ 498 := by
    refine balanced_tail (decodeW_balanced p) ?_
    rw [Fintype.card_fin]
    exact h.chainHits
  refine le_trans (prob_mono ?_) ((k_miss_all src hi hs (fun z => decodeW p z = none)).trans hd)
  intro π hn c
  exact hn (Fin.castLE h.chainFits c) c.isLt

theorem multiply (j b : ℕ) : (2:ℝ≥0∞)^j * (2:ℝ≥0∞)⁻¹ ^ (j+b) = (2:ℝ≥0∞)⁻¹ ^ b := by
  rw [pow_add,← mul_assoc,← mul_pow,ENNReal.mul_inv_cancel (by simp) (by simp),one_pow,one_mul]

theorem slow_bound (h : Trials p u v) :
    prob (slow p u v) ≤ (2:ℝ≥0∞)⁻¹ ^ 160 := by
  have lift (j n : ℕ) (hn : n ≤ 2^j) : (n : ℝ≥0∞) ≤ 2^j := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_le (α := ℝ≥0∞)).mpr hn
  have hr : (Fintype.card (RouteContext p) : ℝ≥0∞) ≤ 2^826 := by
    apply lift
    simp only [RouteContext,PublicKey,Subject,Salt,DomainTag,Label,Bits,
      Fintype.card_prod,Fintype.card_fin,h.width,Profile.msgBytes,ite_eq_left h.eth]
    decide +kernel
  have hc : (Fintype.card (ChainContext p) : ℝ≥0∞) ≤ 2^337 := by
    apply lift
    simp only [ChainContext,DomainTag,Label,LeafIndex,Bits,Fintype.card_prod,Fintype.card_fin,
      h.width,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := h.upper; omega)
  refine (prob_union _ _).trans ((add_le_add (prob_many (slowR_le h))
    (prob_many (slowW_le h))).trans ?_)
  refine (add_le_add (mul_le_mul_left hr _) (mul_le_mul_left hc _)).trans_eq ?_
  rw [show 987 = 826+161 by rfl, show 498 = 337+161 by rfl,multiply,multiply,← two_mul,
    show 161 = 1+160 by rfl]
  simpa only [pow_one] using multiply 1 160

end Graft.Fast
end
end

