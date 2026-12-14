module
public import Graft.Partitions

@[expose] public section
/-!
# Local transfer operators

All off-diagonal slots use the same outside-visit law. A common slot
sums the two disjoint groups' local visit counts. Distinct slots have
two counts, each of which includes cross visits from the other group.
-/
open leanSphincs.MultiUser.Cover
noncomputable section
namespace Graft.PathMean
variable {p : Profile} {s : ℕ}

abbrev Vector := ℕ → ℝ
abbrev Matrix := ℕ → ℕ → ℝ
abbrev Roots := ℕ → ℕ → ℕ → ℕ → ℝ

def mulRow (A : LocalTable) (j : ℕ) (Y : Vector) :=
  ∑ v ∈ pos j, A.one j v * Y v

def diagRow (A : LocalTable) (j : ℕ) (Y : Vector) :=
  ∑ z ∈ moves j, A.pair 2 0 j z.1 z.2 * Y z.1

def splitRow (B : Roots) (d j : ℕ) (Y : Matrix) :=
  ∑ z ∈ (moves j).filter (fun z => 0 < z.2), B d j z.1 z.2 * Y z.1 z.2

def commonRow (A : LocalTable) (j k : ℕ) (Y : Vector) :=
  ∑ v ∈ pos j, ∑ w ∈ pos k, A.one j v * A.one k w * Y (v+w)

def separateRow (A : LocalTable) (d j k : ℕ) (Y : Matrix) :=
  ∑ z ∈ moves j, ∑ e ∈ moves k,
    A.pair 1 d j z.1 z.2 * A.pair 1 d k e.1 e.2 * Y (z.1 + e.2) (z.2 + e.1)

def bySplit (L : ℕ) (a : ℝ) (F : Vector) :=
  (a + ∑ d ∈ Finset.range L, (2:ℝ)^(L-1-d) * F d) / 2^L

def RootLaw (A : LocalTable) (B : Roots) (L J : ℕ) : Prop :=
  ∀ d j v w, d < L → j ≤ J → 0 < v → 0 < w → v+w ≤ j →
    0 ≤ B d j v w ∧ A.pair 2 d j v w * A.pair 2 d j w v ≤ B d j v w ^ 2

theorem out1_nonneg {F : Vector} (t n : ℕ) (hf : ∀ a, 0 ≤ F a) :
    ∀ a, 0 ≤ out1 t F n a := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro a
    rw [out1, oneAdd]
    exact div_nonneg (add_nonneg (mul_nonneg (by positivity) (ih _)) (ih _)) (by positivity)

theorem out2_nonneg {F : Matrix} (t n : ℕ) (hf : ∀ a b, 0 ≤ F a b) :
    ∀ a b, 0 ≤ out2 t F n a b := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro a b
    rw [out2,twoAdd]
    exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) (ih _ _))
      (ih _ _)) (ih _ _)) (by positivity)

theorem le_bySplit (x : Slot p) (f : Slot p → ℝ) (a : ℝ) (F : Vector)
    (ha : f x ≤ a) (hF : ∀ y d, Splits x y d → f y ≤ F d) :
    mean f ≤ bySplit p.L a F := by
  unfold mean bySplit
  rw [Graft.Local.sum_splits x,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine add_le_add ha (Finset.sum_le_sum fun d hd => ?_)
  refine (Finset.sum_le_sum (g := fun _ => F d) (fun y hy =>
    hF y d (Graft.Local.mem_split.mp hy))).trans_eq ?_
  rw [Finset.sum_const,Graft.Local.card_splits x (Finset.mem_range.mp hd),
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem slot_disjoint (C : Column p s) {x y : Slot p} (h : x ≠ y) :
    Disjoint (atSlot C x) (atSlot C y) := disjoint_hits _ h

theorem slot_factor [Nonempty (Word p)] {f : Column p s → ℝ} {S : Visitors s}
    (hf : Uses S f) (x : Slot p) (v : ℕ) (F : Vector)
    (he : ∀ C, f C ≠ 0 → visits S C x = v) :
    mean (fun C => f C * F (atSlot C x).card) =
      mean f * out1 (2^p.L) F (s-S.card) v := by
  have e := one_factor hf Prod.fst uniform_fst x v F (fun C hc => by
    rw [← visits_eq]; exact he C hc)
  rw [Fintype.card_fin] at e
  exact e

theorem pair_factor [Nonempty (Word p)] {f : Column p s → ℝ} {S : Visitors s}
    (hf : Uses S f) (x y : Slot p) (hxy : x ≠ y) (v w : ℕ) (F : Matrix)
    (he : ∀ C, f C ≠ 0 → visits S C x = v ∧ visits S C y = w) :
    mean (fun C => f C * F (atSlot C x).card (atSlot C y).card) =
      mean f * out2 (2^p.L) F (s-S.card) v w := by
  have e := two_factor hf Prod.fst uniform_fst x y hxy v w F (fun C hc => by
    rw [← visits_eq,← visits_eq]; exact he C hc)
  rw [Fintype.card_fin] at e
  exact e

theorem exists_other (x : Slot p) (hL : 0 < p.L) : ∃ y, Splits x y 0 := by
  have hc : 0 < (Graft.Local.splitSlots x 0).card := by
    rw [Graft.Local.card_splits x hL]
    positivity
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hc
  exact ⟨y,Graft.Local.mem_split.mp hy⟩

end Graft.PathMean
end
