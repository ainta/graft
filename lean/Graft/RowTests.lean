module
public import Graft.RowFast
@[expose] public section

/-!
# Finite side conditions

These tests concern only the capacity of the integer representation
and rounded square roots used for two different outgoing slots.
The distributions themselves are certified by the LocalLaw proofs.
-/
open Graft.PathMean
namespace Graft.Lane.Input

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j+1 => every f j && f j

theorem atIndex {f : ℕ → Bool} {n : ℕ} (h : every f n = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|hl
    · rw [he]
      exact h.2
    · exact ih h.1 hl

def rowsTest (P : Input) : Bool :=
  every (fun j => every (fun k =>
    decide (P.row2 (j+1) k (fun _ => 1) (fun _ _ => 1) < base)) (8-j)) 8

theorem rows_fit {P : Input} (h : P.rowsTest = true) : P.RowsFit := by
  intro j k hj hk
  cases j with
  | zero => omega
  | succ j =>
    unfold rowsTest at h
    exact of_decide_eq_true (atIndex (atIndex h j (by omega)) k (by omega))

def rootsTest (P : Input) : Bool :=
  every (fun d => every (fun j => every (fun a => every (fun b =>
    decide (P.pair 2 d j (a+1) (b+1) * P.pair 2 d j (b+1) (a+1) ≤
      P.root d j (a+1) (b+1)^2)) (j-(a+1))) j) 9) P.L

noncomputable section
def table (P : Input) : LocalTable where
  one j i := (P.one j i : ℝ) / P.den 1 j
  pair k d j a b := (P.pair k d j a b : ℝ) / P.den k j

def roots (P : Input) : Roots :=
  fun d j a b => (P.root d j a b : ℝ) / P.den 2 j

theorem roots_fit {P : Input} (h : P.rootsTest = true) :
    RootLaw P.table P.roots P.L 8 := by
  intro d j a b hd hj ha hb hj'
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      unfold rootsTest at h
      have z := of_decide_eq_true (atIndex (atIndex (atIndex (atIndex h d hd) j (by omega))
        a (by omega)) b (by omega))
      constructor
      · unfold roots
        positivity
      simp only [table, roots, div_mul_div_comm,sq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← Nat.cast_mul,← Nat.cast_mul]
      rw [sq] at z
      exact Nat.cast_le.mpr z

structure Verified (P : Input) (p : Profile) : Prop where
  t_decomp : P.L = p.L
  u_decomp : P.u = p.u
  r_decomp : P.r = p.r
  words_pos : 0 < P.words
  L_pos : 0 < P.L
  slots_min : 2 ≤ P.t
  slots_max : P.t ≤ 64
  owner_min : 2 ≤ P.o
  owner_max : P.o ≤ 64
  localLaw : LocalLaw p P.table 8 8
  rows : P.RowsFit
  rootLaw : RootLaw P.table P.roots p.L 8

end
end Graft.Lane.Input

