module
public import Graft.RealWalk
@[expose] public section

/-! # Exact normalization of all five integer row sums -/
open Graft.PathMean
noncomputable section
namespace Graft.Lane.Input
variable (P : Input)

theorem den_add (j k : ℕ) : P.den 1 j * P.den 1 k = P.den 2 (j+k) := by
  rw [den,den,den,pow_add]
  ring

theorem norm_one (j : ℕ) (f : V) (q : ℕ) :
    mulRow P.table j (rv f q) = (P.row1 j f:ℝ) / (P.den 1 j*q) := by
  simp only [mulRow,row1,positiveSum_eq,table,rv,div_mul_div_comm,Nat.cast_sum,
    Nat.cast_mul,Finset.sum_div]

theorem norm_diag (j : ℕ) (f : V) (q : ℕ) :
    diagRow P.table j (rv f q) = (P.diagonal j f:ℝ) / (P.den 2 j*q) := by
  simp only [diagRow,diagonal,movesSum_eq,table,rv,div_mul_div_comm,Nat.cast_sum,
    Nat.cast_mul,Finset.sum_div]

theorem norm_split (d j : ℕ) (g : M) (q : ℕ) :
    splitRow P.roots d j (rm g q) = (P.split d j g:ℝ) / (P.den 2 j*q) := by
  rw [splitRow,Finset.sum_filter,split,movesSum_eq,Nat.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : 0 < z.2
  · simp only [hz,ite_true,roots,rm,div_mul_div_comm,Nat.cast_mul]
  · simp only [hz,ite_false,Nat.cast_zero,zero_div]

theorem norm_common (j k : ℕ) (f : V) (q : ℕ) :
    commonRow P.table j k (rv f q) = (P.common j k f:ℝ) / (P.den 2 (j+k)*q) := by
  rw [← den_add]
  simp only [commonRow,common,positiveSum_eq,table,rv,div_mul_div_comm,Nat.cast_sum,
    Nat.cast_mul,Finset.sum_div]

theorem norm_separate (d j k : ℕ) (g : M) (q : ℕ) :
    separateRow P.table d j k (rm g q) = (P.separate d j k g:ℝ) / (P.den 2 (j+k)*q) := by
  rw [← den_add]
  simp only [separateRow,separate,movesSum_eq,table,rm,div_mul_div_comm,Nat.cast_sum,
    Nat.cast_mul,Finset.sum_div]

theorem norm_depth (a : ℕ) (f : ℕ → ℕ) (d q : ℕ) :
    bySplit P.L ((a:ℝ) / (d*q)) (fun k => (f k:ℝ) / (d*q)) =
      (P.byDepth a f:ℝ) / (P.t * d * q) := by
  rw [bySplit,byDepth,total_eq]
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,t]
  simp only [← mul_div_assoc,← Finset.sum_div,← add_div,div_div]
  ring

theorem norm_diagonal (j : ℕ) (f : V) (g : M) (q : ℕ) :
    bySplit P.L (diagRow P.table j (rv f q)) (fun d => splitRow P.roots d j (rm g q)) =
      (P.row2 j 0 f g:ℝ) / (P.t * P.den 2 (j+0) * q) := by
  simp only [norm_diag,norm_split,row2,ite_true,Nat.add_zero]
  exact norm_depth _ _ _ _ _

theorem norm_cross (j k : ℕ) (hk : 0 < k) (f : V) (g : M) (q : ℕ) :
    bySplit P.L (commonRow P.table j k (rv f q))
      (fun d => separateRow P.table d j k (rm g q)) =
      (P.row2 j k f g:ℝ) / (P.t * P.den 2 (j+k) * q) := by
  simp only [norm_common,norm_separate,row2,ite_eq_right hk.ne']
  exact norm_depth _ _ _ _ _

end Graft.Lane.Input
end

