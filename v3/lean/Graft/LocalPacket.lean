module
public import Graft.LocalProfiles

@[expose] public section

/-!
# The checked integer identity

The difference of the two packed fields is exactly the signed total of
the joint moment multiplied by the number of choices of j of eight places.
-/

namespace Graft.Local.Pack

/-- Direct traversal keeps the kernel evaluation linear in the slot width. -/
def combine (L : ℕ) : List ℕ → ℕ
  | [] => 0
  | z::zs => if L = 0 then 0 else 2^(L-1)*z + combine (L-1) zs

theorem combine_eq (L : ℕ) (zs : List ℕ) :
    combine L zs =
    (List.ofFn fun i : Fin L => 2^(L-1-i.val) * zs[i.val]?.getD 0).sum := by
  induction L generalizing zs with
  | zero => cases zs <;> simp [combine]
  | succ L ih =>
    cases zs with
    | nil => simp [combine]
    | cons z zs =>
      rw [List.ofFn_succ]
      simp only [combine,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ih,List.sum_cons,
        Fin.val_zero,Nat.sub_zero,List.getElem?_cons_zero,Option.getD_some,Fin.val_succ,
        Nat.sub_add_eq,List.getElem?_cons_succ]
      congr 3
      funext i
      rw [Nat.sub_right_comm]

theorem combine_outside (r : GridRow) (L : ℕ) :
    combine L r.splits = r.outside L := by
  simp only [combine_eq,GridRow.outside,GridRow.atSplit,Fin.isLt,ite_true]

def term (L k d : ℕ) (side : Bool) (r : GridRow) : ℕ :=
  let h := r.portion k side
  if h = 0 then 0
  else
    let z := r.atSplit L d
    h * value r.exactWords z (combine L r.splits - z) radix

def packet (p : Profile) (k d : ℕ) (side : Bool) :=
  ((grid p).map (term p.L k d side)).sum

variable {p : Profile} {k j v w : ℕ}

theorem packet_eq (p : Profile) (k d : ℕ) (side : Bool) :
    packet p k d side =
      ∑ m : Box p, (rowAt m).portion k side *
        value (count m) (splitCount m d) (off m - splitCount m d) radix := by
  rw [packet,sum_grid]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : (rowAt m).portion k side = 0 <;> simp [term,h,combine_outside]

variable [SmallGrid p]

theorem field_packet (d : ℕ) (side : Bool) (hk : k = 1 ∨ k = 2)
    (hj : j ≤ 8) (hle : v+w ≤ j) :
    field (packet p k d side) (index j v w) =
      ∑ m : Box p, (rowAt m).portion k side *
        entry (count m) (splitCount m d) (off m - splitCount m d) j v w := by
  rw [packet_eq]
  exact extract_weighted count (fun m => splitCount m d) (fun m => off m - splitCount m d)
    (fun m => (rowAt m).portion k side) (small_sum d side hk) j v w hj hle

theorem signed_field (d : ℕ) (hk : k = 1 ∨ k = 2)
    (hj : j ≤ 8) (hle : v+w ≤ j) :
    (field (packet p k d true) (index j v w) : ℤ) -
      field (packet p k d false) (index j v w) =
      (Nat.choose 8 j : ℤ) * signedTotal (fun m : Box p => splitCount m d) k j v w := by
  rw [field_packet d _ hk hj hle,field_packet d _ hk hj hle]
  simp only [Nat.cast_sum,← Finset.sum_sub_distrib,Int.natCast_mul,← sub_mul,
    signed_portion _ hk,signedTotal,Finset.mul_sum,entry]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem certified (d : ℕ) (hk : k = 1 ∨ k = 2)
    (hj : j ≤ 8) (hle : v+w ≤ j) (a : ℕ)
    (h : field (packet p k d true) (index j v w) =
       field (packet p k d false) (index j v w) + Nat.choose 8 j * a) :
    signedTotal (fun m : Box p => splitCount m d) k j v w = (a : ℤ) := by
  apply mul_left_cancel₀ (show (Nat.choose 8 j : ℤ) ≠ 0 by
    exact_mod_cast (Nat.choose_pos hj).ne')
  rw [← signed_field d hk hj hle,h,Int.natCast_add,Int.natCast_mul]
  ring

end Graft.Local.Pack
end
