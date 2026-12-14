module
public import Graft.Fresh

@[expose] public section

/-!
# GP3 security for deterministic adaptive access to the typed random table

The probability space includes all independent user seeds and the full
typed random function. Attackers have access to the entire answer pair
even when the honest algorithm reads only a prefix. Signing requests
are adaptive and repeatable. The quota is checked only for the user
named in the final claim.
-/

noncomputable section
namespace Graft
open Vault Pos leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

variable {p : Profile} [Layout p] {n r q s : ℕ}

namespace Focus

variable (a : Strategy p n) (i : ℕ) (hr : r ≤ 2^(8*p.msgBytes))

def failure (w : World p n) : Prop :=
  (∃ u, seedTest a i u w) ∨ (∃ u, saltTest a i u w) ∨
  (∃ u, inputTest a i u w) ∨
  (∃ u, freshAt a i u w ∧ outputTest a i u w) ∨
  (∃ u, freshAt a i u w ∧ vectorTest a i u w) ∨
  (firstTime a i w ∧ routeTest a i hr w)

theorem failure_bound [Nonempty (Challenge p)] (eth : p.eth) :
    prob (failure a i hr) ≤ queryRate p n r := by
  have h₁ := prob_many (seed_test a i)
  have h₂ := prob_many (salt_test a i)
  rw [Fintype.card_fin] at h₁ h₂
  unfold failure
  apply (prob_union _ _).trans
  refine (add_le_add h₁ ((prob_union _ _).trans (add_le_add h₂
    ((prob_union _ _).trans (add_le_add (input_all a i)
      ((prob_union _ _).trans (add_le_add (output_all a i eth)
        ((prob_union _ _).trans (add_le_add (vector_all a i eth) (route_all a i eth hr)))))))))).trans ?_
  rw [queryRate,two_mul,mul_add,mul_add]
  exact le_of_eq (by ac_rfl)

theorem no_guess (h : Funds a q s) (w : World p n)
    (hf : ∀ j : Fin (q+p.verifyCalls), ¬failure a j.val hr w) :
    w.Unguessed (Game.trace a w) := by
  intro Q x hx u
  obtain ⟨j,hl,he⟩ := charged a w h ⟨Q,x⟩ hx
  have hk := hf j
  refine ⟨fun g => hk (Or.inl ⟨u,hl,?_⟩),fun g => hk (Or.inr (Or.inl ⟨u,hl,?_⟩)),
    fun g => hk (Or.inr (Or.inr (Or.inl ⟨u,hl,?_⟩)))⟩ <;> rw [he] <;> exact g

theorem no_hit (h : Funds a q s) (w : World p n)
    (hf : ∀ j : Fin (q+p.verifyCalls), ¬failure a j.val hr w) :
    w.Unhit (Game.trace a w) hr := by
  intro x hx
  obtain ⟨j,hl,hf',he⟩ := first a w h hx
  have hk := hf j
  have ht : firstTime a j.val w := ⟨hl,hf'⟩
  constructor
  · intro u
    constructor
    · intro ho
      apply hk
      right; right; right; left
      refine ⟨u,⟨ht,?_⟩,?_⟩
      · rw [he]
        cases x <;> simp only [World.outputHit] at ho
        exact ho.1
      · rw [outputTest,he]; exact ho
    · intro hv
      apply hk
      right; right; right; right; left
      refine ⟨u,⟨ht,?_⟩,?_⟩
      · rw [he]
        cases x <;> simp only [World.vectorHit] at hv
        exact hv.1
      · rw [vectorTest,he]; exact hv
  · intro hr'
    apply hk
    right; right; right; right; right
    refine ⟨ht,?_⟩
    rw [routeTest,he]; exact hr'

end Focus

namespace Game
variable (a : Strategy p n) (hr : r ≤ 2^(8*p.msgBytes))

theorem bad_subset (eth : p.eth) (h : Funds a q s) (w : World p n) (hb : bad a hr w) :
    (¬Distinct w.seeds w.K) ∨
      ∃ j : Fin (q+p.verifyCalls), Focus.failure a j.val hr w := by
  by_contra hx
  have hd : Distinct w.seeds w.K := by_contra fun h => hx (Or.inl h)
  have hf : ∀ j : Fin (q+p.verifyCalls), ¬Focus.failure a j.val hr w :=
    fun j hj => hx (Or.inr ⟨j,hj⟩)
  exact hb ⟨hd,Focus.no_guess a hr h w hf,Focus.no_hit a hr h w hf,
    fun _ _ _ hc => hc.1 eth⟩

theorem bad_bound [Nonempty (Challenge p)] [Nonempty (WotsWord p)] (eth : p.eth)
    (h : Funds a q s) : prob (bad a hr) ≤ romBound p n r (q+p.verifyCalls) := by
  apply (prob_mono (bad_subset a hr eth h)).trans
  apply (prob_union _ _).trans
  apply add_le_add (Setup.bound p)
  have hf := prob_many (fun j : Fin (q+p.verifyCalls) => Focus.failure_bound a j.val hr eth)
  rw [Fintype.card_fin] at hf
  exact hf

include hr in
/-- Security bound with the exact expected maximum coverage. -/
theorem typed_security [Nonempty (Challenge p)] [Nonempty (WotsWord p)] (eth : p.eth)
    (h : Funds a q s) :
    average (fun S : Seeds n => average (fun H : Table p => mark (wins a r S H))) ≤
      romBound p n r (q+p.verifyCalls) :=
  (reduce a hr).trans (bad_bound a hr eth h)

end Game
end Graft
end
end
