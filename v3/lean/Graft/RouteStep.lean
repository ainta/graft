module
public import Graft.LocalSteps
@[expose] public section

/-!
# Propagating a bound through one layer

There are three state quantities. The one-target mean is indexed by the
number of matching owners. The two-target mean has a diagonal state for
two requests at a common owner and a separate state for distinct owners.
Large states are bounded without any truncation of probability mass.
-/
open leanSphincs.MultiUser.Cover
noncomputable section
namespace Graft.PathMean
variable {p : Profile} [Nonempty (Word p)] {s d J : ℕ}
variable {A : LocalTable} {B : Roots}

structure FirstH (p : Profile) (s d : ℕ) (F : Vector) : Prop where
  nn : ∀ i, 0 ≤ F i
  upper : ∀ S : Visitors s, first p d S ≤ F S.card

structure JointH (p : Profile) (s d : ℕ) (D : Vector) (M : Matrix) : Prop where
  dn : ∀ i, 0 ≤ D i
  mn : ∀ i j, 0 ≤ M i j
  diag : ∀ S : Visitors s, joint p d S S ≤ D S.card
  cross : ∀ S T : Visitors s, Disjoint S T → joint p d S T ≤ M S.card T.card

theorem startFirst (p : Profile) (s : ℕ) : FirstH p s 0 (fun _ => 1) :=
  ⟨fun _ => zero_le_one,fun _ => (first_zero _ _).le⟩

theorem startJoint (p : Profile) (s : ℕ) : JointH p s 0 (fun _ => 1) (fun _ _ => 1) :=
  ⟨fun _ => zero_le_one, fun _ _ => zero_le_one,fun _ => (joint_zero _ _ _).le,
    fun _ _ _ => (joint_zero _ _ _).le⟩

theorem slot_law (p : Profile) [Nonempty (Word p)] (s : ℕ) (F : Vector) :
    (mean fun C : Column p s => mean fun x : Slot p => F (atSlot C x).card) =
      out1 (2^p.L) F s 0 := by
  rw [mean_comm]
  apply Eq.trans _ (mean_const (α := Slot p) _)
  refine congrArg mean (funext fun x => ?_)
  have h := out1_law (@Prod.fst (Slot p) (Word p)) uniform_fst
    (Finset.univ : Visitors s) x F 0
  simpa only [Finset.card_univ,Fintype.card_fin,Nat.zero_add,count_eq,
    Finset.univ_inter,atSlot] using h

theorem first_high {F : Vector} (hF : FirstH p s d F) (S : Visitors s) :
    first p (d+1) S ≤ out1 (2^p.L) F s 0 := by
  rw [first_succ,← slot_law p s F]
  refine mean_mono fun C => mean_mono fun x => ?_
  exact (mul_le_of_le_one_left (first_nonneg _ _ _) (wordPart_le S C x)).trans (hF.upper _)

theorem joint_high {D : Vector} {M : Matrix} (h : JointH p s d D M) (S : Visitors s) :
    joint p (d+1) S S ≤ out1 (2^p.L) D s 0 := by
  unfold joint
  rw [split_cols,← slot_law p s D]
  refine mean_mono fun C => ?_
  calc
    _ ≤ mean fun X : History p s d =>
        mean fun x : Slot p => score (atSlot C x) X * score (atSlot C x) X := by
      refine mean_mono fun X => ?_
      have he := cauchy_mean (fun x : Slot p => score (atSlot C x) X)
        (fun _ : Slot p => (1:ℝ))
      simp only [sq, mul_one,mean_const] at he
      refine le_trans ?_ he
      have hx : score S (addCol C X) ≤ mean fun x => score (atSlot C x) X := by
        rw [score_succ]
        exact mean_mono fun x => mul_le_of_le_one_left (score_nonneg _ _) (wordPart_le _ _ _)
      exact mul_self_le_mul_self (score_nonneg _ _) hx
    _ ≤ _ := by
      rw [mean_comm]
      exact mean_mono fun x => h.diag _

def diagApply (p : Profile) (A : LocalTable) (B : Roots) (s j : ℕ)
    (D : Vector) (M : Matrix) :=
  bySplit p.L (diagRow A j (out1 (2^p.L) D (s-j)))
    (fun k => splitRow B k j (out2 (2^p.L) M (s-j)))

def crossApply (p : Profile) (A : LocalTable) (s j l : ℕ) (D : Vector) (M : Matrix) :=
  bySplit p.L (commonRow A j l (out1 (2^p.L) D (s-(j+l))))
    (fun k => separateRow A k j l (out2 (2^p.L) M (s-(j+l))))

theorem first_low (hA : LocalLaw p A J J) {F : Vector} (hF : FirstH p s d F)
    (S : Visitors s) (hj : S.card ≤ J) :
    first p (d+1) S ≤ mulRow A S.card (out1 (2^p.L) F (s-S.card)) := by
  rw [first_succ,mean_comm]
  refine mean_le_of_le fun x => le_trans ?_ (first_step hA S x hj F hF.nn)
  exact mean_mono fun C => mul_le_mul_of_nonneg_left (hF.upper _) (wordPart_nonneg _ _ _)

theorem diag_low (hA : LocalLaw p A J J) (hB : RootLaw A B p.L J)
    (hL : 0 < p.L) {D : Vector} {M : Matrix} (h : JointH p s d D M)
    (S : Visitors s) (hj : S.card ≤ J) :
    joint p (d+1) S S ≤ diagApply p A B s S.card D M := by
  rw [joint_succ,mean_move_in]
  refine mean_le_of_le fun x => le_bySplit x _ _ _ ?_ ?_
  · refine le_trans ?_ (diag_step hA hL S x hj D h.dn)
    refine mean_mono fun C => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (h.diag _) (mul_self_nonneg _)
  · intro y k hk
    refine le_trans ?_ (split_step hA hB S x y hk hj M h.mn)
    exact mean_mono fun C => mul_le_mul_of_nonneg_left (h.cross _ _
      (slot_disjoint C (Graft.Local.split_ne hk))) (mul_nonneg (wordPart_nonneg _ _ _)
        (wordPart_nonneg _ _ _))

theorem cross_low (hA : LocalLaw p A J J) {D : Vector} {M : Matrix}
    (h : JointH p s d D M) (S T : Visitors s) (hst : Disjoint S T)
    (hj : S.card ≤ J) (ht : T.card ≤ J) :
    joint p (d+1) S T ≤ crossApply p A s S.card T.card D M := by
  rw [joint_succ,mean_move_in]
  refine mean_le_of_le fun x => le_bySplit x _ _ _ ?_ ?_
  · refine le_trans ?_ (common_step hA S T hst x hj ht D h.dn)
    exact mean_mono fun C => mul_le_mul_of_nonneg_left (h.diag _) (mul_nonneg
      (wordPart_nonneg _ _ _) (wordPart_nonneg _ _ _))
  · intro y k hk
    refine le_trans ?_ (separate_step hA S T hst x y hk hj ht M h.mn)
    exact mean_mono fun C => mul_le_mul_of_nonneg_left (h.cross _ _
      (slot_disjoint C (Graft.Local.split_ne hk))) (mul_nonneg (wordPart_nonneg _ _ _)
        (wordPart_nonneg _ _ _))

theorem cross_high (p : Profile) {D : Vector} {M : Matrix} (hd : ∀ S : Visitors s,
    joint p d S S ≤ D S.card) (S T : Visitors s)
    (hm : 0 ≤ M S.card T.card) (hs : D S.card * D T.card ≤ M S.card T.card ^ 2) :
    joint p d S T ≤ M S.card T.card :=
  le_of_sq_le_sq ((joint_sq p d S T).trans ((mul_le_mul (hd S) (hd T)
    (joint_nonneg p d T T) ((joint_nonneg p d S S).trans (hd S))).trans hs)) hm

end Graft.PathMean
end
