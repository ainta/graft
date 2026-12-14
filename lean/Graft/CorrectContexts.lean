module
public import Graft.CorrectNumbers

@[expose] public section

/-!
# A single bad event for every seed and every message

Union bounds here range over the *inputs* to the two counter loops.
The same good permutation therefore works for every choice of keys,
salt, message, tree index and child label. All choices may depend on π.
-/

noncomputable section
namespace Graft.Correct
open leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

variable {p : Profile} [Layout p]

abbrev RouteContext (p : Profile) := PublicKey p × Subject p × Salt
abbrev ChainContext (p : Profile) := DomainTag × LeafIndex p × Label p

def noRoute (x : RouteContext p) (π : Rpm.Pi) : Prop :=
  ∀ c, trialAt (Rpm.fixedTable π p) x.1 x.2.1 x.2.2 c = none

def noChain (x : ChainContext p) (π : Rpm.Pi) : Prop :=
  ∀ c, wotsAtHash (Rpm.fixedTable π p) x.1 x.2.1 x.2.2 c = none

def bad (p : Profile) [Layout p] (π : Rpm.Pi) : Prop :=
  (∃ x : RouteContext p, noRoute x π) ∨ (∃ x : ChainContext p, noChain x π)

set_option exponentiation.threshold 512 in
def digestTrial (eth : p.eth) : Cell (Bits 256) (Trial p) :=
  Cell.through (finCongr (show 2^256 = 2^p.sampleBits by
    rw [Profile.sampleBits,ite_eq_left eth]))

theorem trial_eq (eth : p.eth) (π : Rpm.Pi) (x : RouteContext p) (c : Counter) :
    trialAt (Rpm.fixedTable π p) x.1 x.2.1 x.2.2 c =
      decode p ((digestTrial eth).get (Bytes.digest (Rpm.kVal π
        (Input.trial x.1 x.2.1 x.2.2 c).bytes))) := by
  simp only [trialAt,Rpm.fixedTable,Input.usesX,decide_eq_true eth,Bool.not_true,
    Bool.false_eq_true,ite_false,Expansion.trial,dite_eq_left eth,Cell.comp,Cell.first,digestTrial]

theorem noRoute_le (h : Bounds p) (x : RouteContext p) :
    prob (noRoute x) ≤ (2:ℝ≥0∞)⁻¹ ^ 1237 := by
  let src (c : Counter) := (Input.trial x.1 x.2.1 x.2.2 c).bytes
  have hi : Function.Injective src := by
    intro i j he
    exact (Input.trial.inj (Input.bytes_injective he)).2.2.2
  have hs (c) : (src c).length < 136 := by
    simp only [src,Input.bytes,List.length_append,Address.header_length,Input.body,
      Bytes.label_length,Bytes.pack_length,Profile.width,h.width]
    rw [Profile.msgBytes,ite_eq_left h.eth]
    decide
  have hd : prob (fun z => decode p ((digestTrial h.eth).get z) = none) ≤ reject := by
    unfold prob
    rw [(digestTrial h.eth).uniform (fun t => mark (decode p t = none))]
    refine reject_bound (decode_balanced p) ?_
    rw [Fintype.card_fin,Profile.sampleBits,ite_eq_left h.eth]
    exact h.route
  refine le_trans (prob_mono ?_) ((k_miss_all src hi hs
    (fun z => decode p ((digestTrial h.eth).get z) = none)).trans
      ((pow_le_pow_left' hd _).trans reject_pow))
  intro π hn c
  exact (trial_eq h.eth π x c).symm.trans (hn c)

theorem noChain_le (h : Bounds p) (x : ChainContext p) :
    prob (noChain x) ≤ (2:ℝ≥0∞)⁻¹ ^ 1237 := by
  let src (c : Counter) := (Input.encode x.1 x.2.1 x.2.2 c).bytes
  have hi : Function.Injective src := by
    intro i j he
    exact (Input.encode.inj (Input.bytes_injective he)).2.2.2
  have hs (c) : (src c).length < 136 := by
    simp only [src,Input.bytes,List.length_append,Address.header_length,Input.body,
      Bytes.label_length,Bytes.pack_length,Profile.width,h.width]
    decide
  have hd : prob (fun z => decodeW p z = none) ≤ reject := by
    refine reject_bound (decodeW_balanced p) ?_
    rw [Fintype.card_fin]
    exact h.chain
  exact (k_miss_all src hi hs (fun z => decodeW p z = none)).trans
    ((pow_le_pow_left' hd _).trans reject_pow)

set_option exponentiation.threshold 900 in
theorem bad_bound (h : Bounds p) {q : ℕ} (hq : 1 ≤ q) :
    prob (bad p) ≤ (q:ℝ≥0∞)^2 / 2^436 := by
  have lift (n : ℕ) (hn : n ≤ 2^800) : (n : ℝ≥0∞) ≤ 2^800 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_le (α := ℝ≥0∞)).mpr hn
  have hr : (Fintype.card (RouteContext p) : ℝ≥0∞) ≤ 2^800 := by
    apply lift
    simp only [RouteContext,PublicKey,Subject,Salt,DomainTag,Label,Bits,
      Fintype.card_prod,Fintype.card_fin,h.width,Profile.msgBytes,ite_eq_left h.eth]
    decide +kernel
  have hc : (Fintype.card (ChainContext p) : ℝ≥0∞) ≤ 2^800 := by
    apply lift
    simp only [ChainContext,DomainTag,Label,LeafIndex,Bits,Fintype.card_prod,Fintype.card_fin,
      h.width,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := h.upper; omega)
  refine (prob_union _ _).trans ((add_le_add (prob_many (noRoute_le h))
    (prob_many (noChain_le h))).trans ?_)
  exact (add_le_add (mul_le_mul_left hr _) (mul_le_mul_left hc _)).trans (failure_bound hq)

attribute [local irreducible] Search.first

theorem success (π : Rpm.Pi) (good : ¬ bad p π) (s : Seed) (msg : Tx p) :
    ∃ σ, eval (Rpm.fixedTable π p)
      (sign (eval (Rpm.fixedTable π p) (keygen p s)).2 msg) = some σ := by
  let H := Rpm.fixedTable π p
  let t := domainAt H s
  let L := eval H (Dag.labels p s t)
  have hr : Resolved s t H L := Dag.labels_resolved s t H
  rw [keygen_eval H s t L rfl hr]
  change ∃ σ, eval H (sign (s,publicKey t L) msg) = some σ
  rw [sign_eval H s (publicKey t L) L msg hr]
  let m := eval H (subject msg)
  let r := saltAt H s t m
  change ∃ σ, emitted L (encodingAt H t L) r (Search.first (trialAt H (publicKey t L) m r)) =
    some σ
  cases h : Search.first (trialAt H (publicKey t L) m r) with
  | none => exact absurd (Or.inl ⟨(publicKey t L,m,r),Search.first_none.mp h⟩) good
  | some z =>
    obtain ⟨c,a⟩ := z
    rw [emitted_some]
    cases hw : encodingAt H t L (leafIndex a) with
    | none =>
      let i := leafIndex a
      exact absurd (Or.inr ⟨(t,i,L (Pos.encoded p i.val)),Search.first_none.mp hw⟩) good
    | some w => exact ⟨_,rfl⟩

end Graft.Correct
end
end
