module
public import Graft.Budget
public import Graft.Coordinates

@[expose] public section

/-!
# Probability bookkeeping

All probabilities here are finite averages of indicators. In particular
a bound on a fresh test may retain an indicator that the test is actually
eligible. This keeps the multiplicity of shared prefixes inside the
expectation even for adaptively chosen prefixes.
-/

noncomputable section
namespace Graft
open leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

variable {Ω I A : Type} [Fintype Ω] [Fintype I] [Fintype A] [Nonempty A]
variable {n b : ℕ}

def prob (f : Ω → Prop) := average (fun w => mark (f w))

theorem mark_le_one (p : Prop) : mark p ≤ 1 := by
  by_cases h : p <;> simp [h]

theorem prob_mono {f g : Ω → Prop} (h : ∀ w, f w → g w) : prob f ≤ prob g :=
  average_mono fun w => mark_mono (h w)

theorem prob_union (f g : Ω → Prop) :
    prob (fun w => f w ∨ g w) ≤ prob f + prob g := by
  rw [prob,prob,prob,← average_add]
  exact average_mono fun w => mark_or _ _

theorem prob_exists (f : I → Ω → Prop) :
    prob (fun w => ∃ i, f i w) ≤ ∑ i, prob (f i) := by
  unfold prob
  rw [← avg_sum]
  exact average_mono fun _ => mark_ex_sum _

theorem sum_cap {f : I → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ i, f i ≤ c) :
    ∑ i, f i ≤ (Fintype.card I : ℝ≥0∞) * c := by
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])

theorem prob_many {f : I → Ω → Prop} {c : ℝ≥0∞} (h : ∀ i, prob (f i) ≤ c) :
    prob (fun w => ∃ i, f i w) ≤ (Fintype.card I : ℝ≥0∞) * c :=
  (prob_exists f).trans (sum_cap h)

theorem avg_point (x : Bits b) :
    average (fun y => mark (y = x)) = unitRate b := by
  rw [avg_singleton,unitRate]
  simp only [Bits,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

theorem avg_mul_const (f : Ω → ℝ≥0∞) (r : ℝ≥0∞) :
    average (fun w => f w * r) = average f * r := by
  rw [mul_comm,← average_const_mul]
  exact congrArg average (funext fun w => mul_comm _ _)

theorem prob_resample (f : Ω → Prop) (c : Cell Ω A) {r : ℝ≥0∞}
    (h : ∀ w, average (fun x => mark (f (c.set w x))) ≤ r) : prob f ≤ r := by
  rw [prob,Cell.sample c]
  exact average_le_of_le h

theorem prob_charge (eligible hit : Ω → Prop) (pick : Ω → Cell Ω A)
    (stable : ∀ w, eligible w → ∀ x, let w' := (pick w).set w x
        eligible w' ∧ pick w' = pick w)
    (r : ℝ≥0∞)
    (price : ∀ w, eligible w →
      average (fun x => mark (hit ((pick w).set w x))) ≤ r) :
    prob (fun w => eligible w ∧ hit w) ≤ prob eligible * r := by
  rw [prob,prob,← avg_mul_const]
  exact Cell.charge eligible hit pick stable (fun _ => r) price

theorem prob_fixed (eligible hit : Ω → Prop) (c : Cell Ω A)
    (stable : ∀ w, eligible w → ∀ x, eligible (c.set w x))
    (r : ℝ≥0∞)
    (price : ∀ w, eligible w → average (fun x => mark (hit (c.set w x))) ≤ r) :
    prob (fun w => eligible w ∧ hit w) ≤ prob eligible * r :=
  prob_charge eligible hit (fun _ => c) (fun w h x => ⟨stable w h x,rfl⟩) r price

abbrev Other (u : Fin n) := {v : Fin n // v ≠ u}

theorem other_count (u : Fin n) : Fintype.card (Other u) = n-1 := by
  rw [Fintype.card_subtype_compl (fun x => x = u),Fintype.card_fin,Fintype.card_subtype_eq]

theorem sum_pairs {f : (u : Fin n) → Other u → ℝ≥0∞} {r : ℝ≥0∞}
    (h : ∀ u v, f u v ≤ r) :
    (∑ u, ∑ v, f u v) ≤ orderedPairs n * r := by
  have hs (u : Fin n) : ∑ v, f u v ≤ ((n-1 : ℕ) : ℝ≥0∞) * r := by
    simpa only [other_count] using sum_cap (h u)
  simpa only [Fintype.card_fin,orderedPairs,mul_assoc] using sum_cap hs

theorem prob_pairs {f : (u : Fin n) → Other u → Ω → Prop} {r : ℝ≥0∞}
    (h : ∀ u v, prob (f u v) ≤ r) :
    prob (fun w => ∃ u v, f u v w) ≤ orderedPairs n * r := by
  apply (prob_exists (fun u w => ∃ v, f u v w)).trans
  apply le_trans (Finset.sum_le_sum (fun u _ => prob_exists (f u)))
  exact sum_pairs h

end Graft
end
end
