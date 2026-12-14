module
public import Graft.RealRows
@[expose] public section

/-! # Each computed small transition dominates its real counterpart -/
open Graft.PathMean
noncomputable section
namespace Graft.Lane.Input
namespace Verified
variable {P : Input} {p : Profile} {s j k x y : ℕ}

theorem t_eq (h : P.Verified p) : 2^p.L = P.t := by rw [t,h.t_decomp]
theorem o_eq (h : P.Verified p) : 2^p.u = P.o := by rw [o,h.u_decomp]

theorem pos_den (h : P.Verified p) (r i : ℕ) : 0 < P.den r i := by
  have ht : 0 < P.t := lt_of_lt_of_le (by decide) h.slots_min
  have hn := h.words_pos
  unfold den
  positivity

theorem large (h : P.Verified p) (hs : s ≤ 92) (hx : GoodV x) :
    out1 (2^p.L) (oneV x) s 0 ≤ (P.upper s x : ℝ) / unitN := by
  rw [h.t_eq]
  exact one_bound h.slots_min h.slots_max hx hs

theorem vec (h : P.Verified p) (hs : s ≤ 92) (hx : GoodV x)
    (hj : 0 < j) (hl : j ≤ 8) : mulRow P.table j (out1 (2^p.L) (oneV x) (s-j)) ≤
    (P.firstNext s x j : ℝ) / unitN := by
  rw [h.t_eq,out_v h.slots_min h.slots_max hx (by omega : s-j ≤ 92),norm_one,
    firstNext,ite_eq_right hj.ne',ite_eq_left hl]
  have ht : 0 < P.t := lt_of_lt_of_le (by decide) h.slots_min
  apply le_trans _ (up_real _ (Nat.mul_pos (h.pos_den 1 j) (Nat.pow_pos ht)))
  rw [limit_real,Nat.cast_mul,mul_assoc]

theorem diag (h : P.Verified p) (hs : s ≤ 92) (hx : GoodV x) (hy : GoodM y)
    (hj : 0 < j) (hl : j ≤ 8) : diagApply p P.table P.roots s j (oneV x) (twoM y) ≤
    (P.diagNext s x y j : ℝ) / unitN := by
  rw [diagApply,h.t_eq,← h.t_decomp,
    out_v h.slots_min h.slots_max hx (by omega : s-j ≤ 92),
    out_m h.slots_min h.slots_max hy (by omega : s-j ≤ 92),norm_diagonal,
    diagNext,ite_eq_right hj.ne',ite_eq_left hl,small_eq h.rows hj hl]
  have ht : 0 < P.t := lt_of_lt_of_le (by decide) h.slots_min
  apply le_trans _ (up_real _ (Nat.mul_pos (Nat.mul_pos ht (h.pos_den 2 (j+0))) (Nat.pow_pos ht)))
  rw [limit_real,Nat.cast_mul,Nat.cast_mul,mul_assoc ((P.t:ℝ)*P.den 2 (j+0)),Nat.add_zero]

theorem distinct (h : P.Verified p) (hs : s ≤ 92) (hx : GoodV x) (hy : GoodM y)
    (hj : 0 < j) (hk : 0 < k) (hl : j+k ≤ 8) :
    crossApply p P.table s j k (oneV x) (twoM y) ≤
      (P.crossNext s x y j k : ℝ) / unitN := by
  rw [crossApply,h.t_eq,← h.t_decomp,
    out_v h.slots_min h.slots_max hx (by omega : s-(j+k) ≤ 92),
    out_m h.slots_min h.slots_max hy (by omega : s-(j+k) ≤ 92),norm_cross P j k hk,
    crossNext,ite_eq_right hj.ne',ite_eq_right hk.ne',ite_eq_left hl,small_eq h.rows hj hl]
  have ht : 0 < P.t := lt_of_lt_of_le (by decide) h.slots_min
  apply le_trans _ (up_real _ (Nat.mul_pos (Nat.mul_pos ht (h.pos_den 2 (j+k))) (Nat.pow_pos ht)))
  rw [limit_real,Nat.cast_mul,Nat.cast_mul,mul_assoc ((P.t:ℝ)*P.den 2 (j+k))]

end Verified
end Graft.Lane.Input
end

