module

public import Graft.CoverageSpec
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact cardinalities without enumerating the word space

The product of the individual generating functions is evaluated at a
base larger than the entire box of digits. No coefficient can carry into
a neighbour. Thus even the constant-sum code with more than 2^118 words
can be checked using just ordinary integer arithmetic in the kernel.
-/

namespace Graft

theorem count_digit {α : Type} [Fintype α] (f : α → ℕ) (e B : ℕ)
    (hB : Fintype.card α < B) :
    Fintype.card {x // f x = e} = ((∑ x, B ^ f x) / B ^ e) % B := by
  classical
  have pos : 0 < B := Nat.zero_lt_of_lt hB
  let lo (x : α) := if f x < e then B ^ f x else 0
  let eq (x : α) : ℕ := if f x = e then 1 else 0
  let hi (x : α) := if e < f x then B ^ (f x - (e + 1)) else 0
  have form (x : α) : B ^ f x = lo x + B ^ e * (eq x + B * hi x) := by
    rcases lt_trichotomy (f x) e with h | h | h
    · simp [lo, eq, hi, h, Nat.ne_of_lt h, Nat.not_lt_of_ge h.le]
    · simp [lo, eq, hi, h]
    · simp only [lo, eq, hi, ite_eq_right (Nat.not_lt_of_ge h.le), ite_eq_right (Ne.symm (Nat.ne_of_lt h)),
        ite_eq_left h, zero_add]
      rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add, Nat.add_sub_of_le h]
  have small : (∑ x, lo x) < B ^ e := by
    cases e with
    | zero => simp [lo]
    | succ k =>
      refine lt_of_le_of_lt (b := ∑ _ : α, B ^ k) (Finset.sum_le_sum fun x _ => ?_) ?_
      · change (if f x < k + 1 then B ^ f x else 0) ≤ _
        split
        · apply Nat.pow_le_pow_right pos
          omega
        · exact Nat.zero_le _
      · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.pow_succ, mul_comm (B ^ k)]
        exact Nat.mul_lt_mul_of_pos_right hB (Nat.pow_pos pos)
  have hits : (∑ x, eq x) = Fintype.card {x // f x = e} := by
    rw [Fintype.card_subtype, Finset.card_filter]
  have decomp : (∑ x, B ^ f x) =
      (∑ x, lo x) + B ^ e * (Fintype.card {x // f x = e} + B * ∑ x, hi x) := by
    simp only [form, Finset.sum_add_distrib, ← Finset.mul_sum, hits]
  rw [decomp, Nat.add_mul_div_left _ _ (Nat.pow_pos pos), Nat.div_eq_of_lt small,
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((Fintype.card_subtype_le _).trans_lt hB)]

def boxSize {n : ℕ} (cap : Fin n → ℕ) :=
  (List.ofFn fun i => cap i + 1).prod

def wordCount {n : ℕ} (cap : Fin n → ℕ) (e : ℕ) (base : ℕ) : ℕ :=
  ((List.ofFn fun i =>
    (List.ofFn fun j : Fin (cap i + 1) => base ^ j.val).sum).prod / base ^ e) % base

theorem box_word_card {n : ℕ} (cap : Fin n → ℕ) (e B : ℕ)
    (hB : boxSize cap < B) :
    Fintype.card { w : (i : Fin n) → Fin (cap i + 1) // ∑ i, (w i).val = e } =
    wordCount cap e B := by
  let f (w : (i : Fin n) → Fin (cap i + 1)) := ∑ i, (w i).val
  have hb : Fintype.card ((i : Fin n) → Fin (cap i + 1)) < B := by
    simpa only [boxSize, List.prod_ofFn, Fintype.card_pi, Fintype.card_fin] using hB
  rw [count_digit f e B hb]
  simp only [wordCount, List.prod_ofFn, List.sum_ofFn, Fintype.prod_sum, Finset.prod_pow_eq_pow_sum, f]

theorem word_card (p : Profile) (B : ℕ) (hB : boxSize p.cap < B) :
    Fintype.card (Word p) = wordCount p.cap p.e B := box_word_card _ _ _ hB

theorem wots_card (p : Profile) (B : ℕ) (hB : boxSize p.W < B) :
    Fintype.card (WotsWord p) = wordCount p.W p.T B := box_word_card _ _ _ hB

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem word_card_short : Fintype.card (Word short) = 3184 := by
  rw [word_card short (2^20) (by decide +kernel)]
  decide +kernel

theorem wots_card_short :
    Fintype.card (WotsWord short) = 344894644302495526098685255899330036 := by
  rw [wots_card short (2^160) (by decide +kernel)]
  decide +kernel

theorem word_card_swift : Fintype.card (Word swift) = 234 := by
  rw [word_card swift (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_swift :
    Fintype.card (WotsWord swift) = 481066228861970618934619210731358215 := by
  rw [wots_card swift (2^160) (by decide +kernel)]
  decide +kernel

theorem word_card_verifyProfile : Fintype.card (Word verifyProfile) = 349 := by
  rw [word_card verifyProfile (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_verifyProfile :
    Fintype.card (WotsWord verifyProfile) = 435170062493819794662043814414624795 := by
  rw [wots_card verifyProfile (2^160) (by decide +kernel)]
  decide +kernel

theorem word_card_strong : Fintype.card (Word strong) = 1660 := by
  rw [word_card strong (2^24) (by decide +kernel)]
  decide +kernel

theorem wots_card_strong :
    Fintype.card (WotsWord strong) = 6944557416871461069248272458315797346480 := by
  rw [wots_card strong (2^160) (by decide +kernel)]
  decide +kernel

end Graft

end
