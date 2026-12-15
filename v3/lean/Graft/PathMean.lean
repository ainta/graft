module
public import Graft.CoverLevels

@[expose] public section

/-!
# Coverage as a walk with a set of matching histories

Conditional on a fixed history, the future can depend only on which
positions match the current owner. Expose one column of the history at
a time, averaging the target word locally before continuing at its slot.
-/
open leanSphincs.MultiUser.Cover
open scoped Classical
noncomputable section
namespace Graft.PathMean

variable {p : Profile} {s d : ℕ}

abbrev Path (p : Profile) (d : ℕ) := Fin d → Entry p
abbrev Visitors (s : ℕ) := Finset (Fin s)
abbrev Column (p : Profile) (s : ℕ) := Fin s → Entry p
abbrev History (p : Profile) (s d : ℕ) := Fin s → Path p d

def hits {α : Type} [DecidableEq α] (f : Fin s → α) (x : α) : Visitors s :=
  Finset.univ.filter fun i => f i = x

@[simp] theorem mem_hits {α : Type} [DecidableEq α] {f : Fin s → α} {x : α} {i : Fin s} :
    i ∈ hits f x ↔ f i = x := by simp [hits]

def localCover (S : Visitors s) (C : Column p s) (a : Entry p) : Prop :=
  (∃ i ∈ S, (C i).1 = a.1) ∧
    ∀ j : Coord p, ∃ i ∈ S, Supplies p (C i) a j

def openAt (S : Visitors s) (X : History p s d) (y : Path p d) (j : Fin d) : Visitors s :=
  if h : j.val = 0 then S else
    let k : Fin d := ⟨j.val-1,by have := j.isLt; omega⟩
    hits (fun i => (X i k).1) (y k).1

def allOpen (S : Visitors s) (X : History p s d) (y : Path p d) : Prop :=
  ∀ j, localCover (openAt S X y j) (fun i => X i j) (y j)

@[simp] theorem mem_at (A : Fin s → Selection p) (b : Selection p) (j : Fin p.r) (i : Fin s) :
    i ∈ openAt (hits (fun k => (A k).1) b.1) (fun k => (A k).2) b.2 j ↔
      owner p (A i) j = owner p b j := by
  by_cases hj : j.val = 0 <;> simp [openAt, owner, hj, Fin.ext_iff]

theorem covers_eq (A : Fin s → Selection p) (b : Selection p) :
    Covers p (List.ofFn A) b ↔
    allOpen (hits (fun k => (A k).1) b.1) (fun k => (A k).2) b.2 := by
  simp only [Covers, allOpen, localCover, mem_at, List.mem_ofFn]
  simp

def addCol (C : Column p s) (X : History p s d) : History p s (d+1) :=
  fun i => Fin.cons (C i) (X i)

def atSlot (C : Column p s) (x : Slot p) : Visitors s :=
  hits (fun i => (C i).1) x

theorem head_tail (S : Visitors s) (C : Column p s) (X : History p s d)
    (a : Entry p) (y : Path p d) :
    allOpen S (addCol C X) (Fin.cons a y) ↔
      localCover S C a ∧ allOpen (atSlot C a.1) X y := by
  have ht (j : Fin d) :
      openAt S (addCol C X) (Fin.cons a y) j.succ = openAt (atSlot C a.1) X y j := by
    unfold openAt
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    split
    · next h =>
      have he : (⟨j.val,by omega⟩ : Fin (d+1)) = 0 := Fin.ext h
      simp only [he,addCol,Fin.cons_zero,atSlot]
    · next h =>
      have he : (⟨j.val,by omega⟩ : Fin (d+1)) =
          (⟨j.val-1,by have := j.isLt; omega⟩ : Fin d).succ := by
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      simp only [he,addCol,Fin.cons_succ]
  unfold allOpen
  rw [Fin.forall_fin_succ]
  simp only [ht]
  simp [openAt,addCol]

def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases a : P <;> by_cases b : Q <;> simp [ind,a,b]

def wordPart (S : Visitors s) (C : Column p s) (x : Slot p) : ℝ :=
  mean fun w : Word p => ind (localCover S C (x,w))

def score (S : Visitors s) (X : History p s d) : ℝ :=
  mean fun y : Path p d => ind (allOpen S X y)

theorem wordPart_nonneg (S : Visitors s) (C : Column p s) (x : Slot p) :
    0 ≤ wordPart S C x := mean_nonneg fun _ => by unfold ind; split <;> norm_num

theorem score_nonneg (S : Visitors s) (X : History p s d) :
    0 ≤ score S X := mean_nonneg fun _ => by unfold ind; split <;> norm_num

theorem wordPart_le [Nonempty (Word p)] (S : Visitors s) (C : Column p s) (x : Slot p) :
    wordPart S C x ≤ 1 := mean_le_of_le fun _ => by unfold ind; split <;> norm_num

theorem score_le [Nonempty (Word p)] (S : Visitors s) (X : History p s d) :
    score S X ≤ 1 := mean_le_of_le fun _ => by unfold ind; split <;> norm_num

@[simp] theorem score_zero (S : Visitors s) (X : History p s 0) : score S X = 1 := by
  have : Nonempty (Path p 0) := ⟨Fin.elim0⟩
  simp [score, ind, allOpen, mean_const]

theorem score_succ (S : Visitors s) (C : Column p s) (X : History p s d) :
    score S (addCol C X) =
      mean fun x : Slot p => wordPart S C x * score (atSlot C x) X := by
  unfold score
  rw [mean_fin_succ,mean_prod]
  simp only [head_tail,ind_and,mean_const_mul,wordPart,mean_mul_const]

theorem instance_eq (A : Fin s → Selection p) :
    instanceFraction (Covers p) (List.ofFn A) =
      mean fun u => score (hits (fun k => (A k).1) u) (fun k => (A k).2) := by
  have hx : instanceFraction (Covers p) (List.ofFn A) =
      mean (fun b => ind (Covers p (List.ofFn A) b)) := by
    simp [instanceFraction, mean, ind]
  rw [hx,mean_prod]
  simp only [covers_eq,score]

theorem split_pi {A B : Type} [Fintype A] [Fintype B]
    (f : (Fin s → A × B) → ℝ) :
    mean f = mean fun a : Fin s → A => mean fun b : Fin s → B =>
      f (fun i => (a i,b i)) := by
  let e : ((Fin s → A) × (Fin s → B)) ≃ (Fin s → A × B) :=
    ⟨fun z i => (z.1 i,z.2 i), fun z => (fun i => (z i).1,fun i => (z i).2),
      fun _ => rfl, fun _ => rfl⟩
  rw [← mean_equiv e f,mean_prod]
  rfl

theorem split_cols (f : History p s (d+1) → ℝ) :
    mean f = mean fun C : Column p s => mean fun X : History p s d =>
      f (addCol C X) := by
  let e : (Fin s → Entry p × Path p d) ≃ History p s (d+1) :=
    Equiv.piCongrRight (fun _ => Fin.consEquiv (fun _ : Fin (d+1) => Entry p))
  rw [← mean_equiv e f, split_pi]
  rfl
end Graft.PathMean
end
