module
public import Graft.CoverageSpec
public import Graft.Search
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.PiLex

@[expose] public section

/-!
# GRAFT digest decoding

Encoding in mixed radix places the first field in the least significant
part, as in the repeated divisions of the reference decoder. Graph words
are numbered in lexicographic order. The message cutoff removes complete
copies of the whole challenge space. The one-time encoding instead applies
a sum test after reduction to its whole mixed-radix space.
-/

namespace Graft
open leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

abbrev Bits (b : ℕ) := Fin (2 ^ b)
abbrev Salt := Bits 192
abbrev Seed := Bits 256
abbrev Prehash := Bits 384
abbrev Counter := Bits 32
abbrev DomainTag := Bits 152
abbrev Label (p : Profile) := Bits p.bits

/-- GP5 has a fixed 40-byte message and one Keccak-256 challenge hash.
The unused prehashed variant uses the full 48-byte SHAKE prehash and 48-byte challenge reply. -/
abbrev Profile.eth (p : Profile) := 15 ≤ p.version
def Profile.msgBytes (p : Profile) := if p.eth then 40 else 48
def Profile.sampleBits (p : Profile) := if p.eth then 256 else 384
abbrev Subject (p : Profile) := Bits (8 * p.msgBytes)
abbrev Trial (p : Profile) := Bits p.sampleBits

theorem Profile.subject_bound (p : Profile) : 288 ≤ 8 * p.msgBytes ∧ 8 * p.msgBytes ≤ 384 := by
  unfold Profile.msgBytes
  split <;> decide

namespace Codec

variable {A B R : Type}

abbrev Index (A : Type) [Fintype A] := A ≃ Fin (Fintype.card A)

def finIndex (n : ℕ) : Index (Fin n) := finCongr (Fintype.card_fin n).symm

/-- First component is reduced out first. -/
def pair [Fintype A] [Fintype B] (a : Index A) (b : Index B) : Index (A × B) :=
  ((a.prodCongr b).trans (Equiv.prodComm _ _)).trans
    (finProdFinEquiv.trans (finCongr (by rw [Fintype.card_prod, mul_comm])))

/-- Mixed radix product, including heterogeneous lists of radices. -/
noncomputable def tuple : ∀ n (X : Fin n → Type) [∀ i, Fintype (X i)],
    (∀ i, Index (X i)) → Index (∀ i, X i)
  | 0, _, _, _ => Fintype.equivFin _
  | n+1, X, _, e =>
    let step := Fin.consEquiv X
    step.symm.trans ((pair (e 0) (tuple n (fun i => X i.succ) (fun i => e i.succ))).trans
      (finCongr (Fintype.card_congr step)))

noncomputable def word (p : Profile) : Index (Word p) :=
  letI : LinearOrder (Word p) :=
    LinearOrder.lift' (fun w : Word p => toLex w.1) (fun _ _ h => Subtype.ext (toLex.injective h))
  (Fintype.orderIsoFinOfCardEq (Word p) rfl).toEquiv.symm

noncomputable def route (p : Profile) : Index (Challenge p) :=
  pair (finIndex _) (pair (finIndex _) (tuple p.r (fun _ => Entry p)
    (fun _ => pair (finIndex _) (word p))))

abbrev WotsDigits (p : Profile) := (i : Fin p.z) → Fin (p.W i + 1)

noncomputable def wots (p : Profile) : Index (WotsDigits p) :=
  tuple p.z (fun i => Fin (p.W i + 1)) (fun _ => finIndex _)

/-- Exact threshold followed by reduction modulo the size of the encoded
space. Defined even when there are no accepted outputs. -/
def cutoff {K n : ℕ} (m : ℕ) (e : A ≃ Fin n) (x : Fin K) : Option A :=
  if h : x.val < m*n then some (e.symm (finProdFinEquiv.symm (⟨x.val,h⟩ : Fin (m*n))).2)
  else none

theorem cutoff_some {K m n : ℕ} (e : A ≃ Fin n) (x : Fin K) (a : A) :
    cutoff m e x = some a ↔
      ∃ j : Fin m, x.val = (finProdFinEquiv (j, e a)).val := by
  unfold cutoff
  constructor
  · split
    · rename_i h
      intro hh
      let z : Fin (m*n) := ⟨x.val,h⟩
      have h2 : (finProdFinEquiv.symm z).2 = e a :=
        (e.symm_apply_eq.mp (Option.some.inj hh))
      refine ⟨(finProdFinEquiv.symm z).1, ?_⟩
      change z.val = _
      rw [← h2, Prod.mk.eta, Equiv.apply_symm_apply]
    · intro hh; contradiction
  · rintro ⟨j,hj⟩
    have h : x.val < m*n := hj ▸ (finProdFinEquiv (j,e a)).isLt
    rw [dite_eq_left h, show (⟨x.val,h⟩ : Fin (m*n)) = finProdFinEquiv (j,e a)
      from Fin.ext hj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem cutoff_balanced {K m n : ℕ} (e : A ≃ Fin n) (h : m*n ≤ K) :
    Search.Balanced (cutoff (K := K) m e) m := by
  intro a
  rw [Fintype.card_subtype]
  symm
  refine Eq.trans (show m = (Finset.univ : Finset (Fin m)).card by simp) ?_
  refine Finset.card_bij (fun i _ => (finProdFinEquiv (i,e a)).castLE h) ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cutoff_some e _ _).mpr ⟨i,rfl⟩⟩
  · intro i _ j _ hij
    have hl : finProdFinEquiv (i, e a) = finProdFinEquiv (j, e a) :=
      Fin.ext (congrArg (fun x : Fin K => x.val) hij)
    exact (Prod.mk.inj (finProdFinEquiv.injective hl)).1
  · intro x hx
    obtain ⟨j,hj⟩ := (cutoff_some e x a).mp (Finset.mem_filter.mp hx).2
    exact ⟨j, Finset.mem_univ _, Fin.ext hj.symm⟩

def keep (test : A → Prop) [DecidablePred test] (v : Option A) : Option {a // test a} :=
  v.bind fun a => if h : test a then some ⟨a,h⟩ else none

theorem keep_some (test : A → Prop) [DecidablePred test] (v : Option A) (a : {a // test a}) :
    keep test v = some a ↔ v = some a.val := by
  cases v with
  | none => simp [keep]
  | some x =>
    by_cases h : test x
    · simp [keep,h,Subtype.ext_iff]
    · have hn : x ≠ a.val := fun e => h (e.symm ▸ a.property)
      simp [keep,h,hn]

theorem keep_balanced [Fintype R] (test : A → Prop) [DecidablePred test]
    {d : R → Option A} {m : ℕ} (hd : Search.Balanced d m) :
    Search.Balanced (fun x => keep test (d x)) m := by
  intro a
  refine Eq.trans ?_ (hd a.val)
  rw [Fintype.card_subtype, Fintype.card_subtype]
  exact congrArg Finset.card (Finset.filter_congr (fun x _ => keep_some test (d x) a))

end Codec

open Codec

def challengeCopies (p : Profile) :=
  2 ^ p.sampleBits / (p.grind * Fintype.card (Challenge p))

def wotsCopies (p : Profile) := 2 ^ 256 / Fintype.card (WotsDigits p)

noncomputable def decode (p : Profile) : Trial p → Option (Challenge p) :=
  cutoff (challengeCopies p) (route p)

noncomputable def decodeW (p : Profile) (x : Bits 256) : Option (WotsWord p) :=
  keep (fun w : WotsDigits p => ∑ i, (w i).val = p.T) (cutoff (wotsCopies p) (wots p) x)

set_option exponentiation.threshold 512 in
theorem decode_balanced (p : Profile) :
    Search.Balanced (decode p) (challengeCopies p) := by
  refine cutoff_balanced (route p) ?_
  unfold challengeCopies
  by_cases hg : p.grind = 0
  · simp [hg]
  · exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg))).trans
      (Nat.div_mul_le_self _ _)

theorem decodeW_balanced (p : Profile) :
    Search.Balanced (decodeW p) (wotsCopies p) :=
  keep_balanced _ (cutoff_balanced (wots p) (Nat.div_mul_le_self _ _))

theorem card_challenge (p : Profile) : Fintype.card (Challenge p) =
    2 ^ (p.h + p.u) * (Fintype.card (Word p) * 2 ^ p.L) ^ p.r := by
  simp only [Challenge, Selection, Entry, Slot, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, pow_add]
  ring

theorem card_digits (p : Profile) :
    Fintype.card (WotsDigits p) = ∏ i, (p.W i + 1) := by
  simp [WotsDigits, Fintype.card_pi]

end Graft
end
