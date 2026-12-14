module
public import Graft.LocalSpec
public import Graft.Paths

@[expose] public section

/-! Counting the first divergent bit of two slots, including the exact diagonal. -/

noncomputable section
namespace Graft.Local

open PathMean
open scoped Classical

variable {p : Profile} {a b d : ℕ} {x y : Slot p} {A : Type}

theorem prefix_stable (h : a ≤ b) (hb : b ≤ p.L)
    (he : slotPrefix p x b = slotPrefix p y b) :
    slotPrefix p x a = slotPrefix p y a := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact he
  | succ b ih =>
    by_cases ha : a = b + 1
    · rw [ha]; exact he
    refine ih (by omega) (by omega) ?_
    rw [← prefix_parent p x (by omega),← prefix_parent p y (by omega),he]

theorem split_ne (h : Splits x y d) : x ≠ y := by
  intro he
  exact h.2.2 (he ▸ rfl)

def sameSlots (x : Slot p) (d : ℕ) : Finset (Slot p) :=
  Finset.univ.filter fun y => slotPrefix p x d = slotPrefix p y d

def splitSlots (x : Slot p) (d : ℕ) : Finset (Slot p) :=
  Finset.univ.filter fun y => Splits x y d

@[simp] theorem mem_same : y ∈ sameSlots x d ↔ slotPrefix p x d = slotPrefix p y d :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

@[simp] theorem mem_split : y ∈ splitSlots x d ↔ Splits x y d :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem nested (x : Slot p) (hd : d < p.L) :
    sameSlots x (d+1) ⊆ sameSlots x d :=
  fun _ hy => mem_same.mpr (prefix_stable (Nat.le_succ _) hd (mem_same.mp hy))

theorem split_eq (x : Slot p) (hd : d < p.L) :
    splitSlots x d = sameSlots x d \ sameSlots x (d+1) := by
  ext y
  simp only [mem_split,Finset.mem_sdiff,mem_same,Splits,hd,true_and]

def suffixes (x : Slot p) (hd : d ≤ p.L) :
    {y : Slot p // slotPrefix p x d = slotPrefix p y d} ≃ Fin (2^(p.L-d)) where
  toFun y := ⟨y.val.val % 2^(p.L-d),Nat.mod_lt _ (by positivity)⟩
  invFun z := by
    have hp := prefix_lt p x hd
    have hlt : z.val + 2^(p.L-d)*slotPrefix p x d < 2^p.L := by
      calc
        _ < 2^(p.L-d) + 2^(p.L-d)*slotPrefix p x d := Nat.add_lt_add_right z.isLt _
        _ = 2^(p.L-d) * (slotPrefix p x d + 1) := by ring
        _ ≤ 2^(p.L-d) * 2^d := Nat.mul_le_mul_left _ hp
        _ = 2^p.L := by rw [← pow_add,Nat.sub_add_cancel hd]
    refine ⟨⟨_,hlt⟩,?_⟩
    change slotPrefix p x d = (z.val + 2^(p.L-d)*slotPrefix p x d) / 2^(p.L-d)
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt z.isLt,zero_add]
  left_inv y := by
    refine Subtype.ext (Fin.ext ?_)
    change y.val.val % 2^(p.L-d) + 2^(p.L-d)*slotPrefix p x d = _
    obtain ⟨z,hz⟩ := y
    change z.val % 2^(p.L-d) + 2^(p.L-d)*slotPrefix p x d = z.val
    rw [hz,add_comm]
    exact Nat.div_add_mod _ _
  right_inv z := by
    refine Fin.ext ?_
    change (z.val + 2^(p.L-d)*slotPrefix p x d) % 2^(p.L-d) = z.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z.isLt]

theorem card_same (x : Slot p) (hd : d ≤ p.L) :
    (sameSlots x d).card = 2^(p.L-d) := by
  have h := Fintype.card_congr (suffixes x hd)
  rw [Fintype.card_subtype,Fintype.card_fin] at h
  exact h

theorem card_splits (x : Slot p) (hd : d < p.L) :
    (splitSlots x d).card = 2^(p.L-1-d) := by
  rw [split_eq _ hd,Finset.card_sdiff_of_subset (nested _ hd),card_same _ hd.le,
    card_same _ hd,show p.L-d = p.L-1-d+1 by omega,show p.L-(d+1) = p.L-1-d by omega,
    pow_succ]
  omega

theorem sum_splits [AddCommMonoid A] (x : Slot p) (f : Slot p → A) :
    ∑ y, f y = f x + ∑ d ∈ Finset.range p.L, ∑ y ∈ splitSlots x d, f y := by
  have h (d : ℕ) (hd : d ≤ p.L) : ∑ y, f y =
      (∑ y ∈ sameSlots x d, f y) + ∑ j ∈ Finset.range d, ∑ y ∈ splitSlots x j, f y := by
    induction d with
    | zero => simp [sameSlots,prefix_root]
    | succ d ih =>
      rw [ih (by omega),Finset.sum_range_succ,add_comm _ (∑ y ∈ splitSlots x d, f y),
        ← add_assoc,split_eq _ hd,add_comm (∑ y ∈ sameSlots x (d+1),f y),
        Finset.sum_sdiff (nested _ hd)]
  have hfinal : sameSlots x p.L = {x} := by ext y; simp [Fin.ext_iff,eq_comm]
  rw [h _ le_rfl,hfinal,Finset.sum_singleton]

theorem sum_by_split [AddCommMonoid A] (x : Slot p) (f : Slot p → A)
    (g : ℕ → A) (h : ∀ y d, Splits x y d → f y = g d) :
    ∑ y, f y = f x + ∑ d ∈ Finset.range p.L, 2^(p.L-1-d) • g d := by
  rw [sum_splits x]
  refine congrArg (f x + ·) (Finset.sum_congr rfl fun d hd => ?_)
  calc
    _ = ∑ _ ∈ splitSlots x d, g d :=
      Finset.sum_congr rfl fun y hy => h y d (mem_split.mp hy)
    _ = _ := by rw [Finset.sum_const,card_splits _ (Finset.mem_range.mp hd)]

end Graft.Local
end
end
