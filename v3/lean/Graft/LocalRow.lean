module
public import Graft.LocalGrid

@[expose] public section

/-! Identification of the computed row fields with the counts of allowed entries. -/

namespace Graft.Local
open PathMean
open scoped Classical

def GridRow.atSplit (r : GridRow) (L d : ℕ) :=
  if d < L then r.splits[d]?.getD 0 else 0

def GridRow.outside (r : GridRow) (L : ℕ) :=
  (List.ofFn fun d : Fin L => 2^(L-1-d.val) * r.atSplit L d.val).sum

def GridRow.weight (r : GridRow) (k : ℕ) :=
  if k = 1 then r.first else r.second

variable {p : Profile}

def rowAt (m : Box p) : GridRow := describe p.e {} p.cap (degrees m)

theorem sum_grid (p : Profile) (f : GridRow → ℕ) :
    ((grid p).map f).sum = ∑ m : Box p, f (rowAt m) :=
  enumerate_correct p.e {} p.cap f

theorem count_eq (m : Box p) : count m = digit (∏ i, P (degrees m i)) p.e := by
  have hb : 2^24 = base := rfl
  simp only [count,wordCount,List.prod_ofFn,List.sum_ofFn,digit,hb,P_eq]

@[simp] theorem row_count (m : Box p) : (rowAt m).exactWords = count m := by
  rw [count_eq]
  simp only [rowAt,describe,one_mul]

@[simp] theorem row_split (m : Box p) (d : ℕ) :
    (rowAt m).atSplit p.L d = splitCount m d := by
  by_cases hd : d < p.L
  · have hd' : d < p.L + p.g := hd.trans_le (Nat.le_add_right _ _)
    have he (j : Coord p) : degrees (trim d m) j =
        if j.val < d then degrees m j else p.cap j := by
      unfold degrees trim
      split <;> rfl
    simp only [GridRow.atSplit,hd,ite_true,rowAt,describe,List.reverse_nil,
      List.nil_append,tailSplits,List.getElem?_ofFn,hd',dite_true,Option.getD_some,
      splitCount,edgeIndex,count_eq,he,one_mul]
  · simp [GridRow.atSplit,hd,splitCount]

@[simp] theorem row_outside (m : Box p) : (rowAt m).outside p.L = off m := by
  simp only [GridRow.outside,row_split,off]

@[simp] theorem row_first (m : Box p) : (rowAt m).first = weightOne m := by
  simp only [rowAt,describe,weightOne,List.prod_ofFn,degrees,one_mul]

@[simp] theorem row_second (m : Box p) : (rowAt m).second = weightTwo m := by
  simp only [rowAt,describe,weightTwo,List.prod_ofFn,degrees,one_mul]

@[simp] theorem row_sign (m : Box p) : (rowAt m).sign = signAt m := by
  simp only [rowAt,describe,signAt,bitSign,degrees,one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : (m i).val = p.cap i <;> simp [h]

theorem row_weight [Terminal p] (m : Box p) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    (rowAt m).weight k = shell k m := by
  rcases hk with rfl|rfl <;> simp [GridRow.weight,shell_one,shell_two]

end Graft.Local
end
