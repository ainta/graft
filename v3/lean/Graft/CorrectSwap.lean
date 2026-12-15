module
public import Graft.Estimate

@[expose] public section

/-!
# Missing every target value under a uniform permutation

If all n+1 inputs miss, exchange the image of the last input with the
image of an arbitrary point. All earlier inputs still miss. Keep the
original last image, which is a rejected value. From it and the new
permutation one recovers the arbitrary point and the original permutation.
Counting this injection gives a product upper bound without ever treating
the permutation outputs as independent.
-/

noncomputable section
namespace Graft.Correct
open leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

variable {α : Type} [DecidableEq α] {K : ℕ}

def misses (f : Fin K → α) (bad : α → Prop) (n : ℕ) (π : Equiv.Perm α) :=
  ∀ i, i.val < n → bad (π (f i))

def exchange (f : Fin K → α) (bad : α → Prop)
    (hf : Function.Injective f) (n : Fin K) :
    {π // misses f bad (n.val+1) π} × α → {π // misses f bad n.val π} × {x // bad x}
  | (⟨π,hπ⟩,z) =>
    (⟨(Equiv.swap (f n) z).trans π,by
      intro i hi
      rw [Equiv.trans_apply]
      by_cases hz : f i = z
      · rw [hz,Equiv.swap_apply_right]
        exact hπ n (Nat.lt_succ_self n.val)
      · have hi' : f i ≠ f n := fun h => (Nat.ne_of_lt hi) (congrArg Fin.val (hf h))
        rw [Equiv.swap_apply_of_ne_of_ne hi' hz]
        exact hπ i (Nat.lt_succ_of_lt hi)⟩,
      ⟨π (f n),hπ n (Nat.lt_succ_self n.val)⟩)

theorem exchange_inj (f : Fin K → α) (bad : α → Prop)
    (hf : Function.Injective f) (n : Fin K) :
    Function.Injective (exchange f bad hf n) := by
  rintro ⟨⟨π,hπ⟩,z⟩ ⟨⟨ρ,hρ⟩,t⟩ h
  obtain ⟨hs,hy⟩ := Prod.mk.inj h
  have hs' : (Equiv.swap (f n) z).trans π = (Equiv.swap (f n) t).trans ρ :=
    congrArg Subtype.val hs
  have hy' : π (f n) = ρ (f n) := congrArg Subtype.val hy
  have hz : z = t := by
    apply ((Equiv.swap (f n) t).trans ρ).injective
    conv_lhs => rw [← hs',Equiv.trans_apply,Equiv.swap_apply_right,hy']
    rw [Equiv.trans_apply,Equiv.swap_apply_right]
  subst t
  have he : π = ρ := by
    ext i
    obtain ⟨x,hx⟩ := (Equiv.swap (f n) z).surjective i
    rw [← hx]
    exact DFunLike.congr_fun hs' x
  subst ρ
  rfl

variable [Fintype α]

theorem miss_count (f : Fin K → α) (bad : α → Prop)
    (hf : Function.Injective f) (n : Fin K) :
    Fintype.card {π // misses f bad (n.val+1) π} * Fintype.card α ≤
    Fintype.card {π // misses f bad n.val π} * Fintype.card {x // bad x} := by
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective _ (exchange_inj f bad hf n)

theorem prob_card {A : Type} [Fintype A] (P : A → Prop) [Fintype {x // P x}] :
    prob P = (Fintype.card {x // P x} : ℝ≥0∞) / Fintype.card A := by
  simp only [prob,mark,average_indicator,Fintype.card_subtype]

variable [Nonempty α]

theorem miss_step (f : Fin K → α) (bad : α → Prop)
    (hf : Function.Injective f) (n : Fin K) :
    prob (misses f bad (n.val+1)) ≤ prob (misses f bad n.val) * prob bad := by
  rw [prob_card,prob_card,prob_card,div_eq_mul_inv,div_eq_mul_inv _ (Fintype.card (Equiv.Perm α) : ℝ≥0∞),
    mul_right_comm _ _ (_ / _)]
  have hm : ((Fintype.card {π // misses f bad (n.val+1) π} : ℝ≥0∞) * Fintype.card α) ≤
      (Fintype.card {π // misses f bad n.val π} : ℝ≥0∞) * Fintype.card {x // bad x} := by
    exact_mod_cast miss_count f bad hf n
  have he := ENNReal.div_le_div_right hm (Fintype.card α)
  rw [mul_div_assoc,ENNReal.div_self (by simp) (by simp),mul_one,mul_div_assoc] at he
  gcongr

theorem miss_all (f : Fin K → α) (bad : α → Prop) (hf : Function.Injective f) :
    prob (fun π : Equiv.Perm α => ∀ i, bad (π (f i))) ≤ (prob bad)^K := by
  have h (n : ℕ) (hn : n ≤ K) : prob (misses f bad n) ≤ (prob bad)^n := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact average_le_of_le fun _ => mark_le_one _
    | succ n ih =>
      rw [pow_succ]
      exact (miss_step f bad hf ⟨n,hn⟩).trans (mul_le_mul_left (ih (by omega)) _)
  exact (prob_mono fun _ hπ i _ => hπ i).trans (h K le_rfl)

end Graft.Correct
end
end
