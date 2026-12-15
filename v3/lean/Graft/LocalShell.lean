module
public import Graft.LocalPoly

@[expose] public section

/-! Exact coefficient extraction for the boundary weights of one and two words. -/

namespace Graft.Local
open PathMean
open scoped Classical

variable {p : Profile}

theorem top_one (f : Fin 1 → Word p) (i : Coord p) :
    topDigit f i = (f 0).val i := by
  apply le_antisymm
  · simp only [topDigit,Finset.sup_le_iff,Finset.mem_univ,true_implies,Fin.forall_fin_one,le_refl]
  · exact Finset.le_sup (f := fun j => (f j).val i) (Finset.mem_univ 0)

theorem top_two (f : Fin 2 → Word p) (i : Coord p) :
    topDigit f i = max ((f 0).val i) ((f 1).val i) := by
  apply le_antisymm
  · simp only [topDigit,Finset.sup_le_iff,Finset.mem_univ,true_implies,Fin.forall_fin_two,
      le_max_left,le_max_right,and_self]
  · exact max_le (Finset.le_sup (f := fun j => (f j).val i) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun j => (f j).val i) (Finset.mem_univ 1))

abbrev Single (m : Box p) := (i : Coord p) → {a // boundary a (m i)}
abbrev Double (m : Box p) := (i : Coord p) →
    {a : Fin (p.cap i+1) × Fin (p.cap i+1) // boundary (max a.1 a.2) (m i)}

def singleEquiv (m : Box p) :
    {ws : Fin 1 → Word p // onBoundary (topDigit ws) m} ≃
    {a : Single m // ∑ i, (a i).val.val = p.e} where
  toFun w := ⟨fun i => ⟨(w.val 0).val i,by rw [← top_one]; exact w.property i⟩,
    (w.val 0).property⟩
  invFun w := ⟨fun _ => ⟨fun i => (w.val i).val,w.property⟩,
    fun i => by rw [top_one]; exact (w.val i).property⟩
  left_inv w := Subtype.ext (funext (Fin.forall_fin_one.mpr rfl))
  right_inv w := rfl

def cost2 {c : ℕ} (a : Fin (c+1) × Fin (c+1)) := a.1.val + 32*a.2.val

variable [Terminal p]

theorem weight_iff {m : Box p} (a : Double m) :
    (∑ i, cost2 (a i).val) = p.e + 32*p.e ↔
      (∑ i, (a i).val.1.val) = p.e ∧ (∑ i, (a i).val.2.val) = p.e := by
  have small₁ : (∑ i, (a i).val.1.val) < 32 :=
    lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (a i).val.1.isLt))
      Terminal.total
  have small₂ : p.e < 32 := Terminal.weight
  simp only [cost2,Finset.sum_add_distrib,← Finset.mul_sum]
  omega

def doubleEquiv (m : Box p) :
    {ws : Fin 2 → Word p // onBoundary (topDigit ws) m} ≃
    {a : Double m // ∑ i, cost2 (a i).val = p.e + 32*p.e} where
  toFun w := ⟨fun i => ⟨((w.val 0).val i,(w.val 1).val i),
      by rw [← top_two]; exact w.property i⟩,
    (weight_iff _).mpr ⟨(w.val 0).property,(w.val 1).property⟩⟩
  invFun w := ⟨Fin.cons ⟨fun i => (w.val i).val.1,((weight_iff _).mp w.property).1⟩
                  (fun _ => ⟨fun i => (w.val i).val.2,((weight_iff _).mp w.property).2⟩),
    fun i => by rw [top_two]; exact (w.val i).property⟩
  left_inv w := Subtype.ext (funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩))
  right_inv w := rfl

def weightOne (m : Box p) :=
  digit (List.ofFn fun i => polyOne (p.cap i) (m i).val).prod p.e

def weightTwo (m : Box p) :=
  digit (List.ofFn fun i => polyTwo (p.cap i) (m i).val).prod (p.e+32*p.e)

theorem shell_one (m : Box p) : shell 1 m = weightOne m := by
  have hb : Fintype.card (Box p) < base := (card_box p).trans_lt (small p)
  rw [shell,Fintype.card_congr (singleEquiv m)]
  rw [select_digit (fun i a => boundary a (m i)) (fun _ a => a.val) _ hb]
  simp only [polyOne_eq,weightOne,List.prod_ofFn]

theorem shell_two (m : Box p) : shell 2 m = weightTwo m := by
  have hb : Fintype.card ((i : Coord p) → Fin (p.cap i+1) × Fin (p.cap i+1)) < base := by
    have h : boxSize p.cap < 2^12 := Terminal.box
    simp only [boxSize,List.prod_ofFn] at h
    simp only [Fintype.card_pi,Fintype.card_prod,Fintype.card_fin,Finset.prod_mul_distrib]
    have hh := Nat.mul_lt_mul_of_lt_of_lt h h
    exact hh
  rw [shell,Fintype.card_congr (doubleEquiv m)]
  rw [select_digit (fun i (a : Fin (p.cap i+1) × Fin (p.cap i+1)) =>
      boundary (max a.1 a.2) (m i)) (fun _ a => cost2 a) _ hb]
  simp only [cost2,polyTwo_eq,weightTwo,List.prod_ofFn]

end Graft.Local
end
