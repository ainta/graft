module
public import Graft.RowCodec
@[expose] public section

/-! # Extracting all integer transition coefficients without carry -/
open Graft.PathMean
namespace Graft.Lane.Input
variable {l : ℕ} {R : Row}

theorem code_pow (a b : ℕ) : sig a b = base ^ cell a b := by
  rw [sig,Nat.shiftLeft_eq,one_mul,pow_mul,base]

theorem code_pack (F : V) (n : ℕ) : pack F n =
    ∑ i ∈ Finset.range n, F i * base^i := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack_succ,ih,Finset.sum_range_succ,mul_comm (F n)]

def pairAt (i : ℕ) := (i/10,i%10)
def digit (l : ℕ) (R : Row) (i : ℕ) :=
  if pairAt i ∈ moves l then coef R (pairAt i) else 0

theorem pair_cell {z : ℕ × ℕ} (hl : l ≤ 8) (hz : z ∈ moves l) :
    pairAt (cell z.1 z.2) = z := by
  rw [mem_moves] at hz
  apply Prod.ext <;> simp only [pairAt,cell] <;> omega

theorem Linear.pack (h : Linear l R) (hl : l ≤ 8) :
    R (fun i => sig i 0) sig = Lane.pack (digit l R) 100 := by
  rw [h,code_pack]
  have e (z : ℕ × ℕ) : read (fun i => sig i 0) sig z = base ^ cell z.1 z.2 := by
    unfold read
    split
    · rename_i hz
      simp only [hz,code_pow]
    · rw [code_pow]
  simp only [e,digit,ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun z _ => cell z.1 z.2) (fun i _ => pairAt i) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by rwa [pair_cell hl hz]⟩
    rw [mem_moves] at hz
    unfold cell
    omega
  · exact fun _ hi => (Finset.mem_filter.mp hi).2
  · exact fun z hz => pair_cell hl hz
  · intro i _
    simp only [cell,pairAt]
    omega
  · intro z hz
    rw [pair_cell hl hz]

theorem Linear.digit_lt (h : Linear l R) (hR : R (fun _ => 1) (fun _ _ => 1) < base)
    (i : ℕ) : digit l R i < base := by
  unfold digit
  split
  · rename_i hi
    rw [h] at hR
    simp only [read,ite_self,mul_one] at hR
    exact lt_of_le_of_lt (Finset.single_le_sum (f := coef R) (fun _ _ => Nat.zero_le _) hi) hR
  · exact base_pos

theorem Linear.coefficient (h : Linear l R) (hl : l ≤ 8)
    (hR : R (fun _ => 1) (fun _ _ => 1) < base) (z : ℕ × ℕ) (hz : z ∈ moves l) :
    get (R (fun i => sig i 0) sig) (cell z.1 z.2) = coef R z := by
  have hi : cell z.1 z.2 < 100 := by
    rw [mem_moves] at hz
    unfold cell
    omega
  rw [h.pack hl,get_pack (fun i _ => h.digit_lt hR i) hi,digit,pair_cell hl hz,ite_eq_left hz]

def RowsFit (P : Input) : Prop := ∀ j k, 0 < j → j+k ≤ 8 →
  P.row2 j k (fun _ => 1) (fun _ _ => 1) < base

theorem fast_eq {P : Input} (hf : P.RowsFit) {j k : ℕ} (hj : 0 < j)
    (hl : j+k ≤ 8) (f : V) (g : M) : P.fast j k f g = P.row2 j k f g := by
  have h := linear_row P j k
  rw [h f g,fast]
  rw [movesSum_eq]
  exact Finset.sum_congr rfl fun z hz =>
    congrArg (· * read f g z) (h.coefficient hl (hf j k hj hl) z hz)

theorem force_eq (i : ℕ) (f : ℕ → ℕ) : force i f = f i := by cases i <;> rfl

theorem small_eq {P : Input} (hf : P.RowsFit) {j k : ℕ} (hj : 0 < j)
    (hl : j+k ≤ 8) (s x y : ℕ) :
    P.small s x y j k = up (P.row2 j k (v (walkV P.t x (s-(j+k))))
      (m (walkM P.t y (s-(j+k))))) (P.t * P.den 2 (j+k) * P.t^(s-(j+k))) := by
  simp only [small,force_eq,fast_eq hf hj hl]

end Graft.Lane.Input

