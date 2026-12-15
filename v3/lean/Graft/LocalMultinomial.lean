module
public import Graft.LocalCells

@[expose] public section

/-! Exact multinomial probability for accepted column entries. -/

noncomputable section
namespace Graft.Local

open PathMean leanSphincs.MultiUser.Cover
open scoped Classical

variable {α : Type} [Fintype α] {s : ℕ}

def multiplicity (j v w : ℕ) := j.choose v * (j-v).choose w

def ways (a z b j v w : ℕ) := a^v * z^w * b^(j-v-w)

variable (G X Y : α → Prop)

def selected (S : Visitors s) (v w : ℕ) (C : Fin s → α) :=
  (∀ i ∈ S, G (C i)) ∧ (matching X S C).card = v ∧ (matching Y S C).card = w

theorem select_as_sum (sep : ∀ x, X x → ¬Y x) (S : Visitors s) (v w : ℕ) (C : Fin s → α) :
    ind (selected G X Y S v w C) =
      ∑ A ∈ S.powersetCard v, ∑ B ∈ (S \ A).powersetCard w, ind (fixed G X Y S A B C) := by
  have hs : matching Y S C ⊆ S \ matching X S C := by
    intro i hi
    obtain ⟨h1,h2⟩ := matching_mem.mp hi
    exact Finset.mem_sdiff.mpr ⟨h1,fun hx => sep _ (matching_mem.mp hx).2 h2⟩
  have he (A B : Visitors s) : ind (fixed G X Y S A B C) =
      if matching X S C = A then
        if matching Y S C = B then ind (∀ i ∈ S, G (C i)) else 0 else 0 := by
    by_cases ha : matching X S C = A <;> by_cases hb : matching Y S C = B <;>
      simp [fixed,ind,ha,hb]
  simp only [he,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_powersetCard,matching_sub,hs,true_and]
  by_cases hv : (matching X S C).card = v <;> by_cases hw : (matching Y S C).card = w <;>
    simp [selected,ind,hv,hw]

theorem visit_sum {A : Type} [AddCommMonoid A] (S : Visitors s) (v w : ℕ)
    (F : Visitors s → Visitors s → A) (c : A)
    (h : ∀ a b, a ⊆ S → a.card = v → b ⊆ S \ a → b.card = w → F a b = c) :
    (∑ a ∈ S.powersetCard v, ∑ b ∈ (S \ a).powersetCard w, F a b) =
      multiplicity S.card v w • c := by
  have he (a : Visitors s) (ha : a ∈ S.powersetCard v) :
      (∑ b ∈ (S \ a).powersetCard w, F a b) = (S.card-v).choose w • c := by
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp ha
    rw [Finset.sum_congr rfl (fun b hb =>
      h a b hsub hcard (Finset.mem_powersetCard.mp hb).1 (Finset.mem_powersetCard.mp hb).2),
      Finset.sum_const,Finset.card_powersetCard,Finset.card_sdiff_of_subset hsub,hcard]
  rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_powersetCard,multiplicity,
    mul_smul]

theorem multinomial [Nonempty α] (sep : ∀ x, X x → ¬Y x) (S : Visitors s)
    (v w : ℕ) (hle : v+w ≤ S.card) :
    mean (fun C => ind (selected G X Y S v w C)) =
      ((multiplicity S.card v w *
        ways (mass (fun x => G x ∧ X x)) (mass (fun x => G x ∧ Y x))
             (mass (fun x => G x ∧ ¬X x ∧ ¬Y x)) S.card v w : ℕ) : ℝ)
        / (Fintype.card α : ℝ)^S.card := by
  simp only [select_as_sum _ _ _ sep,mean_sum]
  let a := mass (fun x => G x ∧ X x)
  let z := mass (fun x => G x ∧ Y x)
  let b := mass (fun x => G x ∧ ¬X x ∧ ¬Y x)
  let D : ℝ := Fintype.card α
  let u := ((a:ℝ)/D)^v * ((z:ℝ)/D)^w * ((b:ℝ)/D)^(S.card-v-w)
  refine (visit_sum S v w _ u ?_).trans ?_
  · intro A B ha hva hb hvb
    rw [mean_fixed _ _ _ sep ha hb,hva,hvb]
  · dsimp only [u,a,z,b,D]
    rw [nsmul_eq_mul,div_pow,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,
      ← pow_add,← pow_add,show v+w+(S.card-v-w)=S.card by omega,mul_div_assoc']
    simp only [ways,Nat.cast_mul,Nat.cast_pow]

end Graft.Local
end
end
