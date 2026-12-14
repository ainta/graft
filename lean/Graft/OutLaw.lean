module
public import Graft.Outside

@[expose] public section
/-! The distribution of extra visits, without enumerating the set of histories. -/
open leanSphincs.MultiUser.Cover
noncomputable section
namespace Graft.PathMean
variable {s : ℕ} {α β : Type}
variable [Fintype α] [Nonempty α] [Fintype β] [DecidableEq β]

def refresh (i : Fin s) (α : Type) :
    ((Fin s → α) × α) ≃ ((Fin s → α) × α) where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv z := by simp
  right_inv z := by simp

omit [Fintype β] [DecidableEq β] in
theorem mean_refresh (i : Fin s) (f : (Fin s → α) → ℝ) :
    mean f = mean fun a : α => mean fun X => f (Function.update X i a) := by
  have e := mean_equiv (refresh i α) (fun z => f z.1)
  rw [mean_prod,mean_prod (fun z : (Fin s → α) × α => f z.1)] at e
  rw [mean_comm]
  simpa only [refresh,Equiv.coe_fn_mk,mean_const] using e.symm

omit [Fintype α] [Nonempty α] [Fintype β] in
theorem count_update {S : Visitors s} {i : Fin s} (hi : i ∉ S) (g : α → β)
    (x : β) (X : Fin s → α) (a : α) :
    count S g x (Function.update X i a) = count S g x X := by
  apply count_on
  intro j hj
  exact Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _

theorem out1_law (g : α → β) (hg : Uniform g) (S : Visitors s) (x : β)
    (F : ℕ → ℝ) (v : ℕ) :
    mean (fun X => F (v + count S g x X)) = out1 (Fintype.card β) F S.card v := by
  induction S using Finset.induction_on generalizing v with
  | empty => simp [count,mean_const,out1]
  | @insert i S hi ih =>
    rw [mean_refresh i]
    have e (a : α) : (mean fun X : Fin s → α =>
        F (v + count (insert i S) g x (Function.update X i a))) =
        out1 (Fintype.card β) F S.card (v + if g a = x then 1 else 0) := by
      rw [← ih]
      refine congrArg mean (funext fun X => ?_)
      rw [count_insert hi, count_update hi,Function.update_self]
      congr 1
      omega
    simp only [e, Finset.card_insert_of_notMem hi, out1, oneAdd]
    rw [hg (fun a => out1 (Fintype.card β) F S.card (v + if a = x then 1 else 0))]
    rw [mean_by_one x _ (out1 (Fintype.card β) F S.card v)]
    · simp
    · intro y hy
      simp [hy]

theorem out2_law (g : α → β) (hg : Uniform g) (S : Visitors s) (x y : β) (hxy : x ≠ y)
    (F : ℕ → ℕ → ℝ) (v w : ℕ) :
    mean (fun X => F (v + count S g x X) (w + count S g y X)) =
      out2 (Fintype.card β) F S.card v w := by
  induction S using Finset.induction_on generalizing v w with
  | empty => simp [count,mean_const,out2]
  | @insert i S hi ih =>
    rw [mean_refresh i]
    have e (a : α) : (mean fun X : Fin s → α =>
        F (v + count (insert i S) g x (Function.update X i a))
          (w + count (insert i S) g y (Function.update X i a))) =
        out2 (Fintype.card β) F S.card (v + if g a = x then 1 else 0)
          (w + if g a = y then 1 else 0) := by
      rw [← ih]
      refine congrArg mean (funext fun X => ?_)
      rw [count_insert hi,count_insert hi, count_update hi,count_update hi,Function.update_self]
      congr 1 <;> omega
    simp only [e, Finset.card_insert_of_notMem hi, out2, twoAdd]
    rw [hg (fun a => out2 (Fintype.card β) F S.card
      (v + if a = x then 1 else 0) (w + if a = y then 1 else 0))]
    rw [mean_by_two x y hxy _ (out2 (Fintype.card β) F S.card v w)]
    · simp [hxy,Ne.symm hxy]
    · intro z hz hz'
      simp [hz,hz']

theorem one_factor {f : (Fin s → α) → ℝ} {S : Visitors s} (hf : Uses S f)
    (g : α → β) (hg : Uniform g) (x : β) (v : ℕ) (F : ℕ → ℝ)
    (he : ∀ X, f X ≠ 0 → count S g x X = v) :
    mean (fun X => f X * F (hits (fun i => g (X i)) x).card) =
    mean f * out1 (Fintype.card β) F (s-S.card) v := by
  have hu : Uses Sᶜ (fun X => F (v + count Sᶜ g x X)) := by
    intro X Y e; dsimp only
    rw [count_on e]
  have eq := hf.mean_mul hu disjoint_compl_right
  rw [out1_law g hg,Finset.card_compl,Fintype.card_fin] at eq
  refine Eq.trans ?_ eq
  apply congrArg mean
  funext X
  by_cases hz : f X = 0
  · simp [hz]
  rw [count_split S, he X hz]

theorem two_factor {f : (Fin s → α) → ℝ} {S : Visitors s} (hf : Uses S f)
    (g : α → β) (hg : Uniform g) (x y : β) (hxy : x ≠ y) (v w : ℕ)
    (F : ℕ → ℕ → ℝ)
    (he : ∀ X, f X ≠ 0 → count S g x X = v ∧ count S g y X = w) :
    mean (fun X => f X * F (hits (fun i => g (X i)) x).card (hits (fun i => g (X i)) y).card) =
    mean f * out2 (Fintype.card β) F (s-S.card) v w := by
  have hu : Uses Sᶜ (fun X => F (v + count Sᶜ g x X) (w + count Sᶜ g y X)) := by
    intro X Y e; dsimp only
    rw [count_on e, count_on e]
  have eq := hf.mean_mul hu disjoint_compl_right
  rw [out2_law g hg _ x y hxy,Finset.card_compl,Fintype.card_fin] at eq
  refine Eq.trans ?_ eq
  apply congrArg mean
  funext X
  by_cases hz : f X = 0
  · simp [hz]
  rw [count_split S, count_split S, (he X hz).1,(he X hz).2]

end Graft.PathMean
end
