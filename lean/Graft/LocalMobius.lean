module
public import Graft.LocalDistribution

@[expose] public section

/-!
# Finite differences without enumerating the full inclusion-exclusion tree

At a grid point m below the cap, a target contributes to the first
difference precisely when its digit is m+1, with sign -1. At the cap
the contribution is always +1. Multiplying the one-dimensional identity
gives the upper-grid inversion. For a power of the covered word count
the target digit is the maximum of the digits in a tuple of words.
-/

noncomputable section
namespace Graft.Local
open PathMean
open scoped Classical

variable {N : ℕ} {p : Profile}

def bitSign (m : Fin (N+1)) : ℤ := if m.val = N then 1 else -1

def boundary (t m : Fin (N+1)) := m.val = N ∨ m.val+1 = t.val

theorem single_difference (a t m : Fin (N+1)) :
    (bitSign m : ℝ) * ind (boundary t m) * ind (a ≤ m) =
      (if m = Fin.last N then 1 else 0) - (if m.val+1 = t.val ∧ a ≤ m then 1 else 0) := by
  by_cases hl : m.val = N
  · have hm : m = Fin.last N := Fin.ext hl
    have ht : N+1 ≠ t.val := by omega
    simp [bitSign,ind,boundary,ht,hm,Fin.le_last]
  · have hm : m ≠ Fin.last N := fun h => hl (congrArg Fin.val h)
    by_cases ht : m.val+1 = t.val <;> by_cases ha : a ≤ m <;>
      simp [bitSign,ind,boundary,hl,hm,ht,ha]

theorem single_inversion (a t : Fin (N+1)) :
    (∑ m : Fin (N+1), (bitSign m : ℝ) * ind (boundary t m) * ind (a ≤ m)) =
      ind (t ≤ a) := by
  simp only [single_difference,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  by_cases h : t ≤ a
  · have he (m : Fin (N+1)) : ¬(m.val+1 = t.val ∧ a ≤ m) := by omega
    simp [he,ind,h]
  · let z : Fin (N+1) := ⟨t.val-1,by omega⟩
    have ht : z.val+1 = t.val := by unfold z; simp; omega
    have ha : a ≤ z := by change a.val ≤ t.val - 1; omega
    have hm : ∀ m : Fin (N+1), m ≠ z → m.val+1 ≠ t.val := by
      intro m hne he
      apply hne
      exact Fin.ext (by omega)
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)
      (fun m _ hne => ite_eq_right (fun hh => hm m hne hh.1))]
    simp [ht,ha,ind,h]

theorem prod_ind {I : Type} [Fintype I] (P : I → Prop) :
    (∏ i, ind (P i)) = ind (∀ i, P i) := by
  unfold ind
  rw [Finset.prod_boole]
  by_cases h : ∀ i, P i <;> simp [h]

def signAt (m : Box p) : ℤ := ∏ i, bitSign (m i)
def onBoundary (t m : Box p) := ∀ i, boundary (t i) (m i)

theorem inversion (a t : Box p) :
    (∑ m : Box p, (signAt m : ℝ) * ind (onBoundary t m) * ind (a ≤ m)) =
      ind (t ≤ a) := by
  let f := fun (i : Coord p) (u : Fin (p.cap i + 1)) =>
    (bitSign u : ℝ) * ind (boundary (t i) u) * ind (a i ≤ u)
  have h := (Fintype.prod_sum f).symm
  simp only [f,single_inversion,Finset.prod_mul_distrib,prod_ind] at h
  simp only [signAt,Int.cast_prod,onBoundary]
  exact h

def topDigit {k : ℕ} (ws : Fin k → Word p) : Box p :=
  fun i => Finset.univ.sup fun j => (ws j).val i

theorem top_le {k : ℕ} (ws : Fin k → Word p) (a : Box p) :
    topDigit ws ≤ a ↔ ∀ j, (ws j).val ≤ a := by
  constructor
  · exact fun h j i => (Finset.le_sup (f := fun z => (ws z).val i)
       (Finset.mem_univ j)).trans (h i)
  · exact fun h i => Finset.sup_le_iff.mpr fun j _ => h j i

def shell (k : ℕ) (m : Box p) :=
  Fintype.card {ws : Fin k → Word p // onBoundary (topDigit ws) m}

theorem sum_as_card {A : Type} [Fintype A] (P : A → Prop) [Fintype {x // P x}] :
    (∑ x, ind (P x)) = (Fintype.card {x // P x} : ℝ) := by
  simp only [ind,Finset.sum_boole,Fintype.card_subtype]

theorem count_power [Terminal p] (a : Box p) (k : ℕ) :
    (count a : ℝ)^k = ∑ ws : Fin k → Word p, ind (topDigit ws ≤ a) := by
  simp only [top_le]
  rw [sum_as_card,← card_under]
  have e : {ws : Fin k → Word p // ∀ i, (ws i).val ≤ a} ≃ (Fin k → Under a) :=
    @Equiv.subtypePiEquivPi (Fin k) (fun _ => Word p) (fun _ w => w.val ≤ a)
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

theorem grid_power [Terminal p] (a : Box p) (k : ℕ) :
    (count a : ℝ)^k =
      ∑ m : Box p, (signAt m : ℝ) * (shell k m : ℝ) * ind (a ≤ m) := by
  rw [count_power]
  simp only [← inversion a]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_mul,← Finset.mul_sum,sum_as_card]
  rfl

end Graft.Local
end
end
