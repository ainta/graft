module
public import Graft.Setup

@[expose] public section

/-!
# Expected number of keys at an adaptively selected prefix

One key is allowed for free in the count. Every other key at the chosen
prefix accounts for a distinct ordered pair sharing that prefix. This is
a pointwise statement for every possible choice of prefix.
-/

noncomputable section
namespace Graft
open Vault leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ}

namespace Setup

def pairs (w : World p n) : ℝ≥0∞ :=
  ∑ u : Fin n, ∑ v : Other u, mark (tag w.K u = tag w.K v.val)

theorem multiplicity (w : World p n) (t : DomainTag) :
    (∑ u, mark (tag w.K u = t)) ≤ 1 + pairs w := by
  by_cases h : ∃ v, tag w.K v = t
  · obtain ⟨j,hj⟩ := h
    have key (u : Fin n) : mark (tag w.K u = t) ≤
        mark (j = u) + ∑ v : Other u, mark (tag w.K u = tag w.K v.val) := by
      by_cases he : j = u
      · rw [mark_true he]
        exact (mark_le_one _).trans le_self_add
      · apply le_trans _ le_add_self
        apply le_trans _ (Finset.single_le_sum
          (f := fun v : Other u => mark (tag w.K u = tag w.K v.val))
          (fun _ _ => zero_le) (Finset.mem_univ (⟨j,he⟩ : Other u)))
        exact mark_mono fun hu => hu.trans hj.symm
    apply (Finset.sum_le_sum (s := Finset.univ) (fun u _ => key u)).trans
    rw [Finset.sum_add_distrib]
    have e : ∑ u, mark (j = u) = 1 := by
      rw [Finset.sum_eq_single j]
      · exact mark_true rfl
      · exact fun _ _ h => mark_false (Ne.symm h)
      · simp
    rw [e]
    exact le_rfl
  · have hf (u : Fin n) : mark (tag w.K u = t) = 0 :=
      mark_false (fun hu => h ⟨u,hu⟩)
    simp only [hf,Finset.sum_const_zero,zero_le]

theorem mean_pairs : average (pairs (p := p) (n := n)) ≤ orderedPairs n * unitRate 136 := by
  unfold pairs
  rw [avg_sum]
  simp_rw [avg_sum]
  exact sum_pairs (fun u v => tag_pair p u v.val v.property)

theorem eligible_sum [Nonempty (Challenge p)] (eligible : Fin n → World p n → Prop)
    (chosen : World p n → DomainTag)
    (h : ∀ u w, eligible u w → tag w.K u = chosen w) :
    ∑ u, prob (eligible u) ≤ prefixRate n := by
  unfold prob
  rw [← avg_sum]
  have hb (w : World p n) : ∑ u, mark (eligible u w) ≤ 1 + pairs w :=
    (Finset.sum_le_sum (fun u _ => mark_mono (h u w))).trans (multiplicity w (chosen w))
  apply (average_mono hb).trans
  rw [average_add,average_const]
  exact add_le_add le_rfl mean_pairs

theorem eligible_union [Nonempty (Challenge p)] (eligible hit : Fin n → World p n → Prop)
    (chosen : World p n → DomainTag) (r : ℝ≥0∞)
    (h : ∀ u w, eligible u w → tag w.K u = chosen w)
    (bound : ∀ u, prob (fun w => eligible u w ∧ hit u w) ≤ prob (eligible u) * r) :
    prob (fun w => ∃ u, eligible u w ∧ hit u w) ≤ prefixRate n * r := by
  apply (prob_exists (fun u w => eligible u w ∧ hit u w)).trans
  apply (Finset.sum_le_sum (fun u _ => bound u)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul' (eligible_sum eligible chosen h) le_rfl

end Setup
end Graft
end
end
