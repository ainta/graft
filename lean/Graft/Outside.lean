module
public import Graft.PathRec

@[expose] public section

/-! # Independent groups of visits and adding the remaining visits -/
open leanSphincs.MultiUser.Cover
noncomputable section
namespace Graft.PathMean

variable {s : ℕ} {α β : Type}
def Uses (S : Visitors s) (f : (Fin s → α) → ℝ) : Prop :=
  ∀ X Y, (∀ i ∈ S, X i = Y i) → f X = f Y

def blend (S : Visitors s) (X Y : Fin s → α) (i : Fin s) : α :=
  if i ∈ S then X i else Y i

def exchange (S : Visitors s) (α : Type) :
    ((Fin s → α) × (Fin s → α)) ≃ ((Fin s → α) × (Fin s → α)) where
  toFun z := (blend S z.1 z.2, blend S z.2 z.1)
  invFun z := (blend S z.1 z.2, blend S z.2 z.1)
  left_inv z := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [blend, hi]
  right_inv z := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [blend, hi]

theorem Uses.mul {S T : Visitors s} {f g : (Fin s → α) → ℝ}
    (hf : Uses S f) (hg : Uses T g) : Uses (S ∪ T) (fun X => f X * g X) := by
  intro X Y h
  change f X * g X = f Y * g Y
  rw [hf X Y (fun i hi => h i (Finset.mem_union_left _ hi)),
      hg X Y (fun i hi => h i (Finset.mem_union_right _ hi))]

theorem Uses.mean_mul [Fintype α] [Nonempty α] {S T : Visitors s}
    {f g : (Fin s → α) → ℝ} (hf : Uses S f) (hg : Uses T g) (hd : Disjoint S T) :
    mean (fun X => f X * g X) = mean f * mean g := by
  let h (Z : (Fin s → α) × (Fin s → α)) := f Z.1 * g Z.1
  have e := mean_equiv (exchange S α) h
  have hx (X Y : Fin s → α) : f (blend S X Y) = f X :=
    hf _ _ (fun i hi => by simp [blend,hi])
  have hy (X Y : Fin s → α) : g (blend S X Y) = g Y :=
    hg _ _ (fun i hi => by
      have hn : i ∉ S := fun hi' => Finset.disjoint_left.mp hd hi' hi
      simp [blend,hn])
  rw [mean_prod, mean_prod h] at e
  simpa only [h,exchange,Equiv.coe_fn_mk,hx,hy,mean_const,mean_const_mul,mean_mul_const]
    using e.symm

variable [DecidableEq β]

def count (S : Visitors s) (g : α → β) (x : β) (X : Fin s → α) : ℕ :=
  (S.filter (fun i => g (X i) = x)).card

theorem count_eq (S : Visitors s) (g : α → β) (x : β) (X : Fin s → α) :
    count S g x X = (S ∩ hits (fun i => g (X i)) x).card := by
  unfold count
  congr 1
  ext
  simp

theorem count_split (S : Visitors s) (g : α → β) (x : β) (X : Fin s → α) :
    (hits (fun i => g (X i)) x).card = count S g x X + count Sᶜ g x X := by
  rw [count_eq,count_eq,← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    by_cases hi : i ∈ S <;> simp [hi]
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_inter,Finset.mem_compl]
    tauto

theorem count_on {X Y : Fin s → α} {S : Visitors s} (h : ∀ i ∈ S, X i = Y i)
    (g : α → β) (x : β) : count S g x X = count S g x Y := by
  unfold count
  exact congrArg Finset.card (Finset.filter_congr fun i hi => by rw [h i hi])

theorem count_insert {S : Visitors s} {i : Fin s} (hi : i ∉ S)
    (g : α → β) (x : β) (X : Fin s → α) :
    count (insert i S) g x X =
      count S g x X + if g (X i) = x then 1 else 0 := by
  unfold count
  rw [Finset.filter_insert]
  by_cases he : g (X i) = x <;> simp [he,hi]

/-- Add one outside visit. A single specified slot has probability 1/t. -/
def oneAdd (t : ℕ) (F : ℕ → ℝ) (i : ℕ) : ℝ :=
  (((t-1 : ℕ) : ℝ) * F i + F (i+1)) / t

def twoAdd (t : ℕ) (F : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (((t-2 : ℕ) : ℝ) * F i j + F (i+1) j + F i (j+1)) / t

def out1 (t : ℕ) (F : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => F
  | n+1 => oneAdd t (out1 t F n)

def out2 (t : ℕ) (F : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => F
  | n+1 => twoAdd t (out2 t F n)

variable [Fintype α] [Fintype β]
def Uniform (g : α → β) : Prop := ∀ f : β → ℝ, mean (fun a => f (g a)) = mean f

omit [Fintype α] in
theorem uniform_id : Uniform (id : β → β) := fun _ => rfl

omit [DecidableEq β] in
theorem uniform_fst [Nonempty α] : Uniform (@Prod.fst β α) := by
  intro f
  rw [mean_prod]
  simp only [mean_const]

omit [Fintype α] in
theorem mean_by_one (x : β) (f : β → ℝ) (b : ℝ) (he : ∀ y, y ≠ x → f y = b) :
    mean f = (((Fintype.card β-1 : ℕ) : ℝ)*b + f x) / Fintype.card β := by
  unfold mean
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
  have heq : ∑ y ∈ Finset.univ.erase x, f y = (Finset.univ.erase x).card • b :=
    Finset.sum_eq_card_nsmul (fun y hy => he y (Finset.mem_erase.mp hy).1)
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,nsmul_eq_mul]

omit [Fintype α] in
theorem mean_by_two (x y : β) (hxy : x ≠ y) (f : β → ℝ) (b : ℝ)
    (he : ∀ z, z ≠ x → z ≠ y → f z = b) :
    mean f = (((Fintype.card β-2 : ℕ) : ℝ)*b + f x + f y) / Fintype.card β := by
  unfold mean
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y)]
  have hx : x ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hxy,Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ _ hx]
  have heq : ∑ z ∈ (Finset.univ.erase y).erase x, f z =
      ((Finset.univ.erase y).erase x).card • b := by
    apply Finset.sum_eq_card_nsmul
    intro z hz
    exact he z (Finset.mem_erase.mp hz).1
      (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  rw [heq,Finset.card_erase_of_mem hx,Finset.card_erase_of_mem (Finset.mem_univ y),
    Finset.card_univ,nsmul_eq_mul,Nat.sub_sub]

end Graft.PathMean
end
