module
public import Graft.LayerBound
@[expose] public section

/-!
# From kernel numerators to the two real moments

Every positive layer admits an upper bound for every history, including
large counts. A cap at one preserves the bound because the path score is
a probability. The result holds for all s up to 92, the largest occupied
level used in the three concrete reductions.
-/
open Graft.PathMean leanSphincs.MultiUser.Cover
noncomputable section
namespace Graft.Lane.Input
set_option maxRecDepth 1600
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1024

def rawV (F : V) : Vector := fun j => (F (min j 9) : ℝ) / unitN
def rawM (G : M) : Matrix := fun j k => (G (min j 9) (min k 9) : ℝ) / unitN

variable {P : Input} {p : Profile} [Nonempty (Word p)] {s d x y : ℕ}

theorem cap_first {F : V} (h : FirstH p s d (rawV F)) :
    FirstH p s d (oneV (writeV F)) := by
  refine ⟨fun i => by unfold oneV rv; positivity, fun S => ?_⟩
  rw [oneV,rv,v_write,cap_real]
  exact le_min (h.upper S) (mean_le_of_le fun _ => score_le _ _)

theorem joint_one (p : Profile) [Nonempty (Word p)] (d : ℕ) (S T : Visitors s) :
    PathMean.joint p d S T ≤ 1 := by
  refine mean_le_of_le fun X => ?_
  exact (mul_le_of_le_one_left (score_nonneg T X) (score_le S X)).trans (score_le T X)

theorem cap_joint {D : V} {M' : M} (h : JointH p s d (rawV D) (rawM M')) :
    JointH p s d (oneV (writeV D)) (twoM (writeM M')) := by
  refine ⟨fun i => by unfold oneV rv; positivity, fun i j => by unfold twoM rm; positivity,
    fun S => ?_, fun S T hst => ?_⟩
  · rw [oneV,rv,v_write,cap_real]
    exact le_min (h.diag S) (joint_one _ _ _ _)
  · rw [twoM,rm,m_write,cap_real]
    exact le_min (h.cross S T hst) (joint_one _ _ _ _)

namespace Verified
theorem step_first (h : P.Verified p) (hs : s ≤ 92) (hx : GoodV x)
    (hp : FirstH p s d (oneV x)) :
    FirstH p s (d+1) (oneV (writeV (P.firstNext s x))) := by
  apply cap_first
  refine hp.step h.localLaw (fun _ => by unfold rawV; positivity) ?_ ?_
  · intro j hj hl _
    rw [rawV,min_eq_left (by omega : j ≤ 9)]
    exact h.vec hs hx hj hl
  · intro j hj _
    rw [rawV,min_eq_right (by omega : 9 ≤ j),firstNext,ite_eq_right (by decide : 9 ≠ 0),
      ite_eq_right (by decide : ¬ 9 ≤ 8)]
    exact h.large hs hx

theorem step_joint (h : P.Verified p) (hs : s ≤ 92) (hx : GoodV x) (hy : GoodM y)
    (hp : JointH p s d (oneV x) (twoM y)) :
    JointH p s (d+1) (oneV (writeV (P.diagNext s x y)))
      (twoM (writeM (P.crossNext s x y))) := by
  apply cap_joint
  refine hp.step h.localLaw h.rootLaw (by rw [← h.t_decomp]; exact h.L_pos)
    (fun _ => by unfold rawV; positivity) (fun _ _ => by unfold rawM; positivity)
    ?_ ?_ ?_ ?_
  · intro j hj hl _
    rw [rawV,min_eq_left (by omega : j ≤ 9)]
    exact h.diag hs hx hy hj hl
  · intro j hj _
    rw [rawV,min_eq_right (by omega : 9 ≤ j),diagNext,ite_eq_right (by decide : 9 ≠ 0),
      ite_eq_right (by decide : ¬ 9 ≤ 8)]
    exact h.large hs hx
  · intro j k hj hk hl _
    rw [rawM,min_eq_left (by omega : j ≤ 9),min_eq_left (by omega : k ≤ 9)]
    exact h.distinct hs hx hy hj hk hl
  · intro j k hj hk hl _
    rw [rawM,crossNext,ite_eq_right (by omega : min j 9 ≠ 0),
      ite_eq_right (by omega : min k 9 ≠ 0),
      ite_eq_right (by omega : ¬ min j 9 + min k 9 ≤ 8)]
    exact mix_spec _ _

theorem all_first (h : P.Verified p) (hs : s ≤ 92) (r : ℕ) :
    GoodV (P.first s r) ∧ FirstH p s r (oneV (P.first s r)) := by
  induction r with
  | zero =>
    rw [first]
    refine ⟨goodV_write _,?_⟩
    have e : oneV (writeV (fun _ => unitN)) = fun _ => 1 := by
      funext i
      rw [oneV,rv,v_write,min_self,div_self unitR.ne']
    rw [e]
    exact startFirst p s
  | succ r ih =>
    rw [first]
    exact ⟨goodV_write _,h.step_first hs ih.1 ih.2⟩

theorem all_joint (h : P.Verified p) (hs : s ≤ 92) (r : ℕ) :
    GoodV (P.joint s r).1 ∧ GoodM (P.joint s r).2 ∧
    JointH p s r (oneV (P.joint s r).1) (twoM (P.joint s r).2) := by
  induction r with
  | zero =>
    simp only [joint]
    refine ⟨goodV_write (fun _ => unitN),goodM_write (fun _ _ => unitN),?_⟩
    have e : oneV (writeV (fun _ => unitN)) = fun _ => 1 := by
      funext i
      rw [oneV,rv,v_write,min_self,div_self unitR.ne']
    have e' : twoM (writeM (fun _ _ => unitN)) = fun _ _ => 1 := by
      funext i j
      rw [twoM,rm,m_write,min_self,div_self unitR.ne']
    simp only [e,e']
    exact startJoint p s
  | succ r ih =>
    simp only [joint,next]
    exact ⟨goodV_write _,goodM_write _,h.step_joint hs ih.1 ih.2.1 ih.2.2⟩

theorem first_bound (h : P.Verified p) (hs : s ≤ 92) :
    selectionMean s (instanceFraction (Covers p)) ≤ (P.firstNum s:ℝ) / 2^336 := by
  obtain ⟨hx,hp⟩ := h.all_first hs p.r
  have z := hp.finish
  conv at z => rhs; rw [h.o_eq]
  rw [firstNum,h.r_decomp,← show (unitN:ℝ) = 2^336 by simp only [unitN,Nat.cast_pow,Nat.cast_ofNat]]
  exact z.trans (one_bound h.owner_min h.owner_max hx hs)

theorem joint_bound (h : P.Verified p) (hs : s ≤ 92) :
    selectionMean s (fun X => instanceFraction (Covers p) X ^ 2) ≤
      (P.jointNum s:ℝ) / 2^336 := by
  obtain ⟨hx,hy,hp⟩ := h.all_joint hs p.r
  have z := hp.finish
  conv at z => rhs; rw [h.o_eq]
  rw [jointNum,h.r_decomp,← show (unitN:ℝ) = 2^336 by simp only [unitN,Nat.cast_pow,Nat.cast_ofNat]]
  exact z.trans (owner_bound h.owner_min h.owner_max hx hy hs)

end Verified
end Graft.Lane.Input
end

