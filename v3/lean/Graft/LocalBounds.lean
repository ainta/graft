module
public import Graft.LocalExtract

@[expose] public section

/-!
# No carries between visit-count coefficients

Positive and negative contributions are packed separately. Their total
at X=1 is bounded by the number of grid points, times the number of
target pairs, times the number of lists of eight optional entries.
-/

namespace Graft.Local
open PathMean Pack
open scoped Classical

class SmallGrid (p : Profile)  : Prop extends Terminal p where
  fits : boxSize p.cap * (n p)^2 * (2^p.L * n p + 1)^8 < radix

def GridRow.portion (r : GridRow) (k : ℕ) (side : Bool) : ℕ :=
  if r.sign = (if side then 1 else -1) then r.weight k else 0

variable {p : Profile} {k : ℕ}

theorem sign_cases (m : Box p) : signAt m = 1 ∨ signAt m = -1 := by
  rw [← sq_eq_one_iff,signAt,← Finset.prod_pow]
  refine Finset.prod_eq_one (fun i _ => ?_)
  unfold bitSign
  split <;> norm_num

theorem split_le (m : Box p) (d : ℕ) : splitCount m d ≤ off m := by
  by_cases hd : d < p.L
  · rw [off_eq]
    refine le_trans (b := 2^(p.L-1-d) * splitCount m d) ?_
      (Finset.single_le_sum (f := fun j => 2^(p.L-1-j) * splitCount m j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hd))
    conv_lhs => rw [← one_mul (splitCount m d)]
    exact Nat.mul_le_mul_right _ (Nat.pow_pos (by decide))
  · simp [splitCount,hd]

section
variable [Terminal p]

theorem signed_portion (m : Box p) (hk : k = 1 ∨ k = 2) :
    ((rowAt m).portion k true : ℤ) - (rowAt m).portion k false =
      signAt m * (shell k m : ℤ) := by
  rcases sign_cases m with h|h <;>
    simp [GridRow.portion,row_weight m hk,h]

theorem portion_le (m : Box p) (side : Bool) (hk : k = 1 ∨ k = 2) :
    (rowAt m).portion k side ≤ (n p)^2 := by
  unfold GridRow.portion
  by_cases hs : (rowAt m).sign = (if side then 1 else -1)
  · rw [ite_eq_left hs,row_weight m hk,shell]
    refine le_trans (Fintype.card_subtype_le _) ?_
    rw [Fintype.card_fun,card_word,Fintype.card_fin]
    exact Nat.pow_le_pow_right Terminal.words (by omega)
  · rw [ite_eq_right hs]; exact Nat.zero_le _

theorem entry_le (m : Box p) :
    count m + off m ≤ 2^p.L * n p := by
  let x : Slot p := ⟨0,by positivity⟩
  rw [← mass_all x,← card_entry]
  unfold mass
  have he (u : Entry p) (_ : u ∈ Finset.univ) :
      (if allowed x m u then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  simpa only [Finset.card_univ,smul_eq_mul,mul_one] using
    (Finset.sum_le_card_nsmul _ _ _ he)

theorem value_le (m : Box p) (d : ℕ) :
    value (count m) (splitCount m d) (off m - splitCount m d) 1 ≤
      (2^p.L * n p + 1)^8 := by
  simp only [value,one_pow,mul_one,Nat.add_sub_of_le (split_le m d)]
  exact Nat.pow_le_pow_left (Nat.succ_le_succ (entry_le m)) _

end

theorem small_sum [SmallGrid p] (d : ℕ) (side : Bool) (hk : k = 1 ∨ k = 2) :
    (∑ m : Box p, (rowAt m).portion k side *
      value (count m) (splitCount m d) (off m - splitCount m d) 1) < radix := by
  refine lt_of_le_of_lt ?_ (SmallGrid.fits (p := p))
  rw [← card_box,← Finset.card_univ,mul_assoc,← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun m _ =>
    Nat.mul_le_mul (portion_le m side hk) (value_le m d))

end Graft.Local
end
