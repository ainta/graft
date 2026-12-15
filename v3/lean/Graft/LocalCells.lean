module
public import Graft.LocalSpec

@[expose] public section

/-!
# Three disjoint classes of visits

Independently sampled entries satisfy a common restriction. Among the
entries in S we designate disjoint classes X and Y. Compute the measure
of one fixed pair of sets of visitors, leaving all positions outside S
unconstrained.
-/

noncomputable section
namespace Graft.Local

open PathMean leanSphincs.MultiUser.Cover
open scoped Classical

variable {α : Type} [Fintype α] {s : ℕ}

def mass (P : α → Prop) : ℕ := ∑ x, if P x then 1 else 0

theorem mean_ind (P : α → Prop) :
    mean (fun x => ind (P x)) = (mass P : ℝ) / Fintype.card α := by
  simp only [mean,mass,ind,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem mean_cells [Nonempty α] (S : Visitors s) (P : Fin s → α → Prop) :
    (mean fun C : Fin s → α => ind (∀ i ∈ S, P i (C i))) =
      ∏ i ∈ S, mean (fun x => ind (P i x)) := by
  let g := fun i x => if i ∈ S then ind (P i x) else 1
  have he (C : Fin s → α) : ind (∀ i ∈ S, P i (C i)) = ∏ i, g i (C i) := by
    unfold g
    rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    simp only [ind,Finset.prod_boole]
    split <;> simp
  simp only [he]
  rw [mean_prod_pi g]
  refine (Finset.prod_subset (f := fun i => mean (g i)) (Finset.subset_univ S)
      (fun i _ hi => by simp only [g,ite_eq_right hi,mean_const])).symm.trans ?_
  exact Finset.prod_congr rfl fun i hi => by simp only [g,ite_eq_left hi]

def matching (P : α → Prop) (S : Visitors s) (C : Fin s → α) :=
  S.filter fun i => P (C i)

@[simp] theorem matching_mem {P : α → Prop} {S : Visitors s} {C : Fin s → α} {i : Fin s} :
    i ∈ matching P S C ↔ i ∈ S ∧ P (C i) := Finset.mem_filter

theorem matching_eq (P : α → Prop) (S A : Visitors s) (C : Fin s → α) (ha : A ⊆ S) :
    matching P S C = A ↔ ∀ i ∈ S, P (C i) ↔ i ∈ A := by
  constructor
  · intro h i hi
    rw [← h,matching_mem,and_iff_right hi]
  · intro h
    ext i
    rw [matching_mem]
    exact ⟨fun e => (h i e.1).mp e.2,fun e => ⟨ha e,(h i (ha e)).mpr e⟩⟩

theorem matching_sub (P : α → Prop) (S : Visitors s) (C : Fin s → α) :
    matching P S C ⊆ S := fun _ h => (matching_mem.mp h).1

variable (G X Y : α → Prop)

def fixed (S A B : Visitors s) (C : Fin s → α) :=
  (∀ i ∈ S, G (C i)) ∧ matching X S C = A ∧ matching Y S C = B

def cellWhere (A B : Visitors s) (i : Fin s) (x : α) :=
  G x ∧ (X x ↔ i ∈ A) ∧ (Y x ↔ i ∈ B)

theorem fixed_iff {S A B : Visitors s} (ha : A ⊆ S) (hb : B ⊆ S \ A) (C : Fin s → α) :
    fixed G X Y S A B C ↔ ∀ i ∈ S, cellWhere G X Y A B i (C i) := by
  have hb' : B ⊆ S := fun _ h => (Finset.mem_sdiff.mp (hb h)).1
  rw [fixed,matching_eq _ _ _ _ ha,matching_eq _ _ _ _ hb']
  constructor
  · exact fun h i hi => ⟨h.1 i hi,h.2.1 i hi,h.2.2 i hi⟩
  · exact fun h => ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2.1,
      fun i hi => (h i hi).2.2⟩

theorem mean_fixed [Nonempty α] (sep : ∀ x, X x → ¬Y x)
    {S A B : Visitors s} (ha : A ⊆ S) (hb : B ⊆ S \ A) :
    mean (fun C => ind (fixed G X Y S A B C)) =
      ((mass (fun x => G x ∧ X x) : ℝ) / Fintype.card α)^A.card *
      ((mass (fun x => G x ∧ Y x) : ℝ) / Fintype.card α)^B.card *
      ((mass (fun x => G x ∧ ¬X x ∧ ¬Y x) : ℝ) / Fintype.card α)^(S.card-A.card-B.card) := by
  simp only [fixed_iff _ _ _ ha hb]
  rw [mean_cells,← Finset.prod_sdiff ha,← Finset.prod_sdiff hb]
  have first (i) (hi : i ∈ A) :
      cellWhere G X Y A B i = fun x => G x ∧ X x := by
    have hn : i ∉ B := fun h => (Finset.mem_sdiff.mp (hb h)).2 hi
    funext x
    simp only [cellWhere,hi,hn,iff_true,iff_false]
    exact propext ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,sep x h.2⟩⟩
  have second (i) (hi : i ∈ B) :
      cellWhere G X Y A B i = fun x => G x ∧ Y x := by
    have hn : i ∉ A := (Finset.mem_sdiff.mp (hb hi)).2
    funext x
    simp only [cellWhere,hi,hn,iff_true,iff_false]
    exact propext ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun hx => sep x hx h.2,h.2⟩⟩
  have third (i) (hi : i ∈ (S \ A) \ B) :
      cellWhere G X Y A B i = fun x => G x ∧ ¬X x ∧ ¬Y x := by
    obtain ⟨hi,hb'⟩ := Finset.mem_sdiff.mp hi
    have ha' := (Finset.mem_sdiff.mp hi).2
    funext x
    simp only [cellWhere,ha',hb',iff_false]
  simp only [mean_ind]
  rw [Finset.prod_congr rfl (fun i hi => show
       ((mass (cellWhere G X Y A B i) : ℝ) / Fintype.card α) =
       ((mass (fun x => G x ∧ X x) : ℝ) / Fintype.card α) by rw [first i hi]) (s₁ := A),
      Finset.prod_congr rfl (fun i hi => show
       ((mass (cellWhere G X Y A B i) : ℝ) / Fintype.card α) =
       ((mass (fun x => G x ∧ Y x) : ℝ) / Fintype.card α) by rw [second i hi]) (s₁ := B),
      Finset.prod_congr rfl (fun i hi => show
       ((mass (cellWhere G X Y A B i) : ℝ) / Fintype.card α) =
       ((mass (fun x => G x ∧ ¬X x ∧ ¬Y x) : ℝ) / Fintype.card α) by rw [third i hi])
         (s₁ := (S \ A) \ B)]
  simp only [Finset.prod_const,Finset.card_sdiff_of_subset hb,Finset.card_sdiff_of_subset ha]
  ring

end Graft.Local
end
end
