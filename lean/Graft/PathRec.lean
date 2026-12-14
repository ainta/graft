module
public import Graft.LocalSpec

@[expose] public section

/-!
# One- and two-target route recurrences

The two targets in a second moment use the *same* random columns.
Consequently their future scores are correlated even if their current
owners differ. The recurrence keeps this correlation.
-/
open leanSphincs.MultiUser.Cover
noncomputable section
namespace Graft.PathMean

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
variable {p : Profile} {s d : ℕ}

def first (p : Profile) (d : ℕ) (S : Visitors s) : ℝ :=
  mean fun X : History p s d => score S X

def joint (p : Profile) (d : ℕ) (S T : Visitors s) : ℝ :=
  mean fun X : History p s d => score S X * score T X

theorem first_nonneg (p : Profile) (d : ℕ) (S : Visitors s) : 0 ≤ first p d S :=
  mean_nonneg fun _ => score_nonneg _ _

theorem joint_nonneg (p : Profile) (d : ℕ) (S T : Visitors s) : 0 ≤ joint p d S T :=
  mean_nonneg fun _ => mul_nonneg (score_nonneg _ _) (score_nonneg _ _)

theorem joint_symm (p : Profile) (d : ℕ) (S T : Visitors s) :
    joint p d S T = joint p d T S := by
  unfold joint
  simp only [mul_comm]

@[simp] theorem first_zero (p : Profile) (S : Visitors s) : first p 0 S = 1 := by
  have : Nonempty (History p s 0) := ⟨fun _ => Fin.elim0⟩
  simp [first,mean_const]

@[simp] theorem joint_zero (p : Profile) (S T : Visitors s) : joint p 0 S T = 1 := by
  have : Nonempty (History p s 0) := ⟨fun _ => Fin.elim0⟩
  simp [joint,mean_const]

omit [Fintype γ] in
theorem mean_mul_mean (f : α → ℝ) (g : β → ℝ) :
    mean f * mean g = mean fun x => mean fun y => f x * g y := by
  simp only [mean_const_mul,mean_mul_const]

theorem mean_move_in (f : α → β → γ → ℝ) :
    (mean fun a => mean fun b => mean fun c => f a b c) =
      mean fun b => mean fun c => mean fun a => f a b c := by
  rw [mean_comm]
  exact congrArg mean (funext fun b => mean_comm (fun a c => f a b c))

theorem first_succ (p : Profile) (d : ℕ) (S : Visitors s) :
    first p (d+1) S =
      mean fun C : Column p s => mean fun x : Slot p =>
        wordPart S C x * first p d (atSlot C x) := by
  unfold first
  rw [split_cols]
  refine congrArg mean (funext fun C => ?_)
  simp only [score_succ]
  rw [mean_comm]
  simp only [mean_const_mul]

theorem joint_succ (p : Profile) (d : ℕ) (S T : Visitors s) :
    joint p (d+1) S T =
      mean fun C : Column p s => mean fun x : Slot p => mean fun y : Slot p =>
        (wordPart S C x * wordPart T C y) * joint p d (atSlot C x) (atSlot C y) := by
  unfold joint
  rw [split_cols]
  refine congrArg mean (funext fun C => ?_)
  simp only [score_succ, mean_mul_mean]
  rw [mean_move_in]
  simp only [← mean_const_mul]
  refine congrArg mean (funext fun x => congrArg mean (funext fun y => ?_))
  refine congrArg mean (funext fun X => ?_)
  ring

theorem level_first (p : Profile) (s : ℕ) :
    selectionMean s (instanceFraction (Covers p)) =
      mean fun a : Fin s → Fin (2^p.u) => mean fun u => first p p.r (hits a u) := by
  unfold selectionMean first
  rw [split_pi]
  refine congrArg mean (funext fun a => ?_)
  simp only [instance_eq]
  rw [mean_comm]

theorem level_joint (p : Profile) (s : ℕ) :
    selectionMean s (fun L => instanceFraction (Covers p) L ^ 2) =
      mean fun a : Fin s → Fin (2^p.u) => mean fun u => mean fun v =>
        joint p p.r (hits a u) (hits a v) := by
  unfold selectionMean joint
  rw [split_pi]
  refine congrArg mean (funext fun a => ?_)
  simp only [instance_eq,sq,mean_mul_mean]
  rw [mean_move_in]

omit [Fintype β] [Fintype γ] in
theorem cauchy_mean (f g : α → ℝ) :
    (mean fun a => f a * g a) ^ 2 ≤
      (mean fun a => f a ^ 2) * (mean fun a => g a ^ 2) := by
  simp only [mean,div_pow,div_mul_div_comm,sq (Fintype.card α : ℝ)]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)

theorem joint_sq (p : Profile) (d : ℕ) (S T : Visitors s) :
    joint p d S T ^ 2 ≤ joint p d S S * joint p d T T := by
  simpa only [joint,sq] using
    cauchy_mean (fun X : History p s d => score S X) (fun X => score T X)

theorem score_empty (X : History p s (d+1)) : score ∅ X = 0 := by
  have hx (y : Path p (d+1)) : ¬allOpen ∅ X y := by
    intro h
    have hh := (h 0).1
    simp [openAt] at hh
  simp [score, ind, hx, mean]

@[simp] theorem first_empty (p : Profile) (s d : ℕ) :
    first p (d+1) (∅ : Visitors s) = 0 := by
  simp [first,score_empty,mean]

@[simp] theorem joint_empty (p : Profile) (d : ℕ) (T : Visitors s) :
    joint p (d+1) ∅ T = 0 := by
  simp [joint,score_empty,mean]

end Graft.PathMean
end
