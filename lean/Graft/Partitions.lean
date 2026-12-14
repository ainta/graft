module
public import Graft.OutLaw
public import Graft.LocalSplit

@[expose] public section
/-! # Partitioning local scores by the number of visits to each slot -/
open leanSphincs.MultiUser.Cover
noncomputable section
namespace Graft.PathMean

variable {p : Profile} {s : ℕ} {α : Type} [DecidableEq α]
theorem disjoint_hits (f : Fin s → α) {x y : α} (h : x ≠ y) :
    Disjoint (hits f x) (hits f y) := by
  apply Finset.disjoint_left.mpr
  intro i hx hy
  exact h ((mem_hits.mp hx).symm.trans (mem_hits.mp hy))

theorem visits_eq (S : Visitors s) (C : Column p s) (x : Slot p) :
    visits S C x = count S Prod.fst x C := (count_eq S Prod.fst x C).symm

theorem visits_le (S : Visitors s) (C : Column p s) (x : Slot p) :
    visits S C x ≤ S.card := Finset.card_le_card Finset.inter_subset_left

theorem visits_add_le (S : Visitors s) (C : Column p s) {x y : Slot p} (h : x ≠ y) :
    visits S C x + visits S C y ≤ S.card := by
  have hd : Disjoint (S ∩ atSlot C x) (S ∩ atSlot C y) :=
    (disjoint_hits (fun i => (C i).1) h).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [visits,visits,← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)

theorem visits_union (S T : Visitors s) (hd : Disjoint S T) (C : Column p s) (x : Slot p) :
    visits (S ∪ T) C x = visits S C x + visits T C x := by
  rw [visits,visits,visits,Finset.union_inter_distrib_right]
  exact Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_left Finset.inter_subset_left)

theorem word_zero {S : Visitors s} {C : Column p s} {x : Slot p} (hz : visits S C x = 0) :
    wordPart S C x = 0 := by
  have he (w : Word p) : ¬localCover S C (x,w) := by
    intro h
    obtain ⟨i,hi,e⟩ := h.1
    have hm : i ∈ S ∩ atSlot C x := Finset.mem_inter.mpr ⟨hi, mem_hits.mpr e⟩
    exact (Finset.card_pos.mpr ⟨i,hm⟩).ne' hz
  simp [wordPart, ind, he,mean]

theorem uses_word (S : Visitors s) (x : Slot p) : Uses S (fun C => wordPart S C x) := by
  intro C D e
  have he (w : Word p) : localCover S C (x,w) ↔ localCover S D (x,w) := by
    unfold localCover
    exact and_congr (exists_congr fun i => and_congr_right fun hi => by rw [e i hi])
      (forall_congr' fun j => exists_congr fun i => and_congr_right fun hi => by rw [e i hi])
  simp only [wordPart,he]

theorem uses_one (S : Visitors s) (x : Slot p) (v : ℕ) : Uses S (atOne S x v) := by
  intro X Y h
  have e : wordPart S X x = wordPart S Y x := uses_word S x X Y h
  unfold atOne
  rw [e,visits_eq,visits_eq,count_on h]

theorem uses_two (S : Visitors s) (x y : Slot p) (v w : ℕ) : Uses S (atTwo S x y v w) := by
  intro X Y h
  have e : wordPart S X x = wordPart S Y x := uses_word S x X Y h
  simp only [atTwo,e,visits_eq,count_on h]

theorem atOne_support {S : Visitors s} {C : Column p s} {x : Slot p} {v : ℕ}
    (h : atOne S x v C ≠ 0) : visits S C x = v := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem atTwo_support {S : Visitors s} {C : Column p s} {x y : Slot p} {v w : ℕ}
    (h : atTwo S x y v w C ≠ 0) : visits S C x = v ∧ visits S C y = w := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem atOne_nonneg (S : Visitors s) (x : Slot p) (v : ℕ) (C : Column p s) :
    0 ≤ atOne S x v C := by
  unfold atOne
  split
  · exact wordPart_nonneg _ _ _
  · exact le_rfl

theorem atTwo_nonneg (S : Visitors s) (x y : Slot p) (v w : ℕ) (C : Column p s) :
    0 ≤ atTwo S x y v w C := by
  unfold atTwo
  split
  · exact wordPart_nonneg _ _ _
  · exact le_rfl

def pos (j : ℕ) := Finset.Icc 1 j
def moves (j : ℕ) :=
  (pos j ×ˢ Finset.range (j+1)).filter fun z => z.1 + z.2 ≤ j

@[simp] theorem mem_pos {v j : ℕ} : v ∈ pos j ↔ 0 < v ∧ v ≤ j := by simp [pos]; omega

@[simp] theorem mem_moves {z : ℕ × ℕ} {j : ℕ} :
    z ∈ moves j ↔ 0 < z.1 ∧ z.1 + z.2 ≤ j := by
  simp only [moves,Finset.mem_filter,Finset.mem_product,mem_pos,Finset.mem_range]
  omega

theorem one_part (S : Visitors s) (C : Column p s) (x : Slot p) :
    wordPart S C x = ∑ v ∈ pos S.card, atOne S x v C := by
  by_cases hz : visits S C x = 0
  · simp [atOne,word_zero hz]
  rw [Finset.sum_eq_single_of_mem (visits S C x)
    (mem_pos.mpr ⟨Nat.pos_of_ne_zero hz,visits_le S C x⟩)]
  · simp [atOne]
  · intro z _ hn
    exact ite_eq_right (Ne.symm hn)

theorem two_part (S : Visitors s) (C : Column p s) (x y : Slot p) (hxy : x ≠ y) :
    wordPart S C x = ∑ z ∈ moves S.card, atTwo S x y z.1 z.2 C := by
  by_cases hz : visits S C x = 0
  · simp [atTwo,word_zero hz]
  let z := (visits S C x,visits S C y)
  rw [Finset.sum_eq_single_of_mem z
    (mem_moves.mpr ⟨Nat.pos_of_ne_zero hz,visits_add_le S C hxy⟩)]
  · simp [atTwo,z]
  · intro u _ hn
    exact ite_eq_right fun e => hn (Prod.ext e.1.symm e.2.symm)

theorem one_square (S : Visitors s) (C : Column p s) (x y : Slot p) (hxy : x ≠ y) :
    wordPart S C x ^ 2 = ∑ z ∈ moves S.card, atTwo S x y z.1 z.2 C ^ 2 := by
  by_cases hz : visits S C x = 0
  · simp [atTwo,word_zero hz]
  let z := (visits S C x,visits S C y)
  rw [Finset.sum_eq_single_of_mem z
    (mem_moves.mpr ⟨Nat.pos_of_ne_zero hz,visits_add_le S C hxy⟩)]
  · simp [atTwo,z]
  · intro u _ hn
    have he : ¬(visits S C x = u.1 ∧ visits S C y = u.2) :=
      fun e => hn (Prod.ext e.1.symm e.2.symm)
    simp [atTwo,he]

theorem diff_product (S : Visitors s) (C : Column p s) (x y : Slot p) (hxy : x ≠ y) :
    wordPart S C x * wordPart S C y =
      ∑ z ∈ (moves S.card).filter (fun z => 0 < z.2),
        atTwo S x y z.1 z.2 C * atTwo S y x z.2 z.1 C := by
  by_cases hz : visits S C x = 0
  · simp [atTwo,word_zero hz]
  by_cases hw : visits S C y = 0
  · simp [atTwo,word_zero hw]
  let z := (visits S C x,visits S C y)
  have hm : z ∈ moves S.card := mem_moves.mpr ⟨Nat.pos_of_ne_zero hz,visits_add_le S C hxy⟩
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_filter.mpr ⟨hm,Nat.pos_of_ne_zero hw⟩)]
  · simp [atTwo,z]
  · intro u _ hn
    have he : ¬(visits S C x = u.1 ∧ visits S C y = u.2) :=
      fun e => hn (Prod.ext e.1.symm e.2.symm)
    simp [atTwo,he]

end Graft.PathMean
end
