module
public import Graft.LocalPacking

@[expose] public section

/-! Carry-free coefficient extraction for the full sum of packed rows. -/

namespace Graft.Local.Pack

variable {I : Type} [Fintype I]

theorem extract (R : ℕ) (e c : I → ℕ) (t : I) (hi : Function.Injective e)
    (ht : (∑ i, c i) < R) :
    ((∑ i, c i * R^(e i)) / R^(e t)) % R = c t := by
  have hp : 0 < R := Nat.zero_lt_of_lt ht
  let low (i : I) := if e i < e t then c i * R^(e i) else 0
  let hit (i : I) := if e i = e t then c i else 0
  let high (i : I) := if e t < e i then c i * R^(e i - (e t+1)) else 0
  have split (i : I) : c i * R^(e i) =
      low i + R^(e t) * (hit i + R * high i) := by
    rcases lt_trichotomy (e i) (e t) with h|h|h
    · simp [low,hit,high,h,Nat.ne_of_lt h,Nat.not_lt_of_ge h.le]
    · simp [low,hit,high,h,mul_comm]
    · have hh : R^(e i) = R^(e t) * R * R^(e i-(e t+1)) := by
        rw [← pow_succ,← pow_add,Nat.add_sub_of_le h]
      simp only [low,hit,high,h,ite_true,ite_eq_right (Nat.not_lt_of_ge h.le),
        ite_eq_right (Ne.symm (Nat.ne_of_lt h)),zero_add]
      rw [hh]
      ring
  have h_low : (∑ i, low i) < R^(e t) := by
    cases h : e t with
    | zero => simp [low,h]
    | succ k =>
      refine lt_of_le_of_lt (b := ∑ i, c i * R^k) (Finset.sum_le_sum fun i _ => ?_) ?_
      · unfold low
        split
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))
        · exact Nat.zero_le _
      · rw [← Finset.sum_mul,pow_succ,mul_comm (R^k)]
        exact Nat.mul_lt_mul_of_pos_right ht (Nat.pow_pos hp)
  have h_hit : (∑ i, hit i) = c t := by
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t)
      (fun i _ hn => ite_eq_right (fun h => hn (hi h)))]
    exact ite_eq_left rfl
  have h_rem : c t < R :=
    lt_of_le_of_lt (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)) ht
  have decomp : (∑ i, c i * R^(e i)) =
      (∑ i, low i) + R^(e t) * (c t + R * ∑ i, high i) := by
    simp only [split,Finset.sum_add_distrib,← Finset.mul_sum,h_hit]
  rw [decomp,Nat.add_mul_div_left _ _ (Nat.pow_pos hp),Nat.div_eq_of_lt h_low,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h_rem]

def radix : ℕ := 2^160

theorem expand_weighted (a z b h : I → ℕ) (X : ℕ) :
    (∑ i, h i * value (a i) (z i) (b i) X) =
      ∑ r : Ix, (∑ i, h i * coefficient (a i) (z i) (b i) r) * X^(degree r) := by
  simp only [expand,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem extract_weighted (a z b h : I → ℕ)
    (ht : (∑ i, h i * value (a i) (z i) (b i) 1) < radix)
    (j v w : ℕ) (hj : j ≤ 8) (hle : v+w ≤ j) :
    field (∑ i, h i * value (a i) (z i) (b i) radix) (index j v w) =
      ∑ i, h i * entry (a i) (z i) (b i) j v w := by
  let r : Ix := ⟨⟨j,by omega⟩,⟨v,by dsimp; omega⟩,⟨w,by dsimp; omega⟩⟩
  simp only [expand_weighted,one_pow,mul_one] at ht
  rw [expand_weighted,field,Nat.shiftRight_eq_div_pow,pow_mul]
  exact extract radix degree _ r degree_inj ht

end Graft.Local.Pack
end
