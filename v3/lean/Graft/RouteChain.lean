module
public import Graft.RouteStep
@[expose] public section

/-!
# From conditional transitions to per-level bounds

Only states of total size at most J need the full local transition. We
can use a single diagonal envelope for all larger states, and bound
any other entry from the two new diagonals by Cauchy–Schwarz.
-/
open leanSphincs.MultiUser.Cover
noncomputable section
namespace Graft.PathMean
variable {p : Profile} [Nonempty (Word p)] {s d J : ℕ}
variable {A : LocalTable} {B : Roots}

theorem FirstH.step (hA : LocalLaw p A J J) {F G : Vector} (h : FirstH p s d F)
    (hn : ∀ j, 0 ≤ G j)
    (hl : ∀ j, 0 < j → j ≤ J → j ≤ s →
      mulRow A j (out1 (2^p.L) F (s-j)) ≤ G j)
    (hh : ∀ j, J < j → j ≤ s → out1 (2^p.L) F s 0 ≤ G j) :
    FirstH p s (d+1) G := by
  refine ⟨hn, fun S => ?_⟩
  have hs := S.card_le_univ
  rw [Fintype.card_fin] at hs
  by_cases hz : S.card = 0
  · rw [Finset.card_eq_zero.mp hz,first_empty]
    exact hn _
  by_cases hj : S.card ≤ J
  · exact (first_low hA h S hj).trans (hl _ (Nat.pos_of_ne_zero hz) hj hs)
  exact (first_high h S).trans (hh _ (lt_of_not_ge hj) hs)

theorem JointH.step (hA : LocalLaw p A J J) (hB : RootLaw A B p.L J)
    (hL : 0 < p.L) {D E : Vector} {M N : Matrix} (h : JointH p s d D M)
    (hd : ∀ j, 0 ≤ E j) (hn : ∀ j k, 0 ≤ N j k)
    (hl : ∀ j, 0 < j → j ≤ J → j ≤ s → diagApply p A B s j D M ≤ E j)
    (hh : ∀ j, J < j → j ≤ s → out1 (2^p.L) D s 0 ≤ E j)
    (hc : ∀ j k, 0 < j → 0 < k → j+k ≤ J → j+k ≤ s →
      crossApply p A s j k D M ≤ N j k)
    (ht : ∀ j k, 0 < j → 0 < k → J < j+k → j+k ≤ s → E j * E k ≤ N j k ^ 2) :
    JointH p s (d+1) E N := by
  have he (S : Visitors s) : joint p (d+1) S S ≤ E S.card := by
    have hs := S.card_le_univ
    rw [Fintype.card_fin] at hs
    by_cases hz : S.card = 0
    · rw [Finset.card_eq_zero.mp hz,joint_empty]
      exact hd _
    by_cases hj : S.card ≤ J
    · exact (diag_low hA hB hL h S hj).trans (hl _ (Nat.pos_of_ne_zero hz) hj hs)
    exact (joint_high h S).trans (hh _ (lt_of_not_ge hj) hs)
  refine ⟨hd,hn,he,fun S T hst => ?_⟩
  have hs := (S ∪ T).card_le_univ
  rw [Fintype.card_fin,Finset.card_union_of_disjoint hst] at hs
  by_cases hz : S.card = 0
  · rw [Finset.card_eq_zero.mp hz,joint_empty]
    exact hn _ _
  by_cases hw : T.card = 0
  · rw [Finset.card_eq_zero.mp hw,joint_symm,joint_empty]
    exact hn _ _
  by_cases hj : S.card+T.card ≤ J
  · exact (cross_low hA h S T hst (by omega) (by omega)).trans (hc _ _
      (Nat.pos_of_ne_zero hz) (Nat.pos_of_ne_zero hw) hj hs)
  exact cross_high p he S T (hn _ _) (ht _ _ (Nat.pos_of_ne_zero hz)
    (Nat.pos_of_ne_zero hw) (lt_of_not_ge hj) hs)

theorem owner_one (t s : ℕ) (x : Fin t) (F : Vector) :
    (mean fun a : Fin s → Fin t => F (hits a x).card) = out1 t F s 0 := by
  let _ : Nonempty (Fin t) := ⟨x⟩
  have h := out1_law id uniform_id (Finset.univ : Visitors s) x F 0
  simpa only [Finset.card_univ,Fintype.card_fin,Nat.zero_add,count_eq,Finset.univ_inter,
    id_eq] using h

theorem owner_two (t s : ℕ) (x y : Fin t) (hxy : x ≠ y) (M : Matrix) :
    (mean fun a : Fin s → Fin t => M (hits a x).card (hits a y).card) =
      out2 t M s 0 0 := by
  let _ : Nonempty (Fin t) := ⟨x⟩
  have h := out2_law id uniform_id (Finset.univ : Visitors s) x y hxy M 0 0
  simpa only [Finset.card_univ,Fintype.card_fin,Nat.zero_add,count_eq,Finset.univ_inter,
    id_eq] using h

theorem FirstH.finish {F : Vector} (h : FirstH p s p.r F) :
    selectionMean s (instanceFraction (Covers p)) ≤ out1 (2^p.u) F s 0 := by
  rw [level_first,mean_comm]
  refine mean_le_of_le fun x => ?_
  rw [← owner_one _ s x]
  exact mean_mono fun a => h.upper _

def ownerBound (t s : ℕ) (D : Vector) (M : Matrix) :=
  (((t-1 : ℕ) : ℝ) * out2 t M s 0 0 + out1 t D s 0) / t

theorem JointH.finish {D : Vector} {M : Matrix} (h : JointH p s p.r D M) :
    selectionMean s (fun X => instanceFraction (Covers p) X ^ 2) ≤
      ownerBound (2^p.u) s D M := by
  rw [level_joint,mean_move_in]
  refine mean_le_of_le fun x => ?_
  let E := fun y : Fin (2^p.u) => if y = x then out1 (2^p.u) D s 0 else
    out2 (2^p.u) M s 0 0
  refine le_trans (b := mean E) (mean_mono fun y => ?_) ?_
  · by_cases hy : y = x
    · subst y
      simp only [E,ite_true]
      rw [← owner_one _ s x]
      exact mean_mono fun a => h.diag _
    simp only [E,ite_eq_right hy]
    rw [← owner_two _ s x y (Ne.symm hy)]
    exact mean_mono fun a => h.cross _ _ (disjoint_hits a (Ne.symm hy))
  · rw [mean_by_one x E (out2 (2^p.u) M s 0 0)]
    · simp only [E,ite_true,Fintype.card_fin,ownerBound,le_refl]
    · intro y hy
      exact ite_eq_right hy

end Graft.PathMean
end

