module
public import Graft.Position

@[expose] public section

/-!
# Secret expansion order

Each graph consumes disjoint chunks of one SHAKE256 call. The order is
descending layer, ascending owner, descending heap number, then ascending
guard digit. Each one-time key similarly uses a single call in digit order.
-/

namespace Graft

namespace Expansion

variable (p : Profile)

abbrev GuardKey := ℕ × ℕ × ℕ × ℕ
abbrev GuardBox := Fin p.r × Fin p.ownerBound × Fin p.g × Bits p.L

def erase (v : GuardBox p) : GuardKey :=
  (v.1.val, v.2.1.val, v.2.2.1.val, v.2.2.2.val)

def ok (v : GuardBox p) : Prop :=
  v.2.1.val < p.owners v.1.val ∧ v.2.2.2.val < 2^p.depth v.2.2.1.val

def order (v : GuardKey) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  let z := 2^(p.depth v.2.2.1) + v.2.2.2
  toLex (p.r-v.1, toLex (v.2.1, toLex (2^(p.L+1)-z, v.2.2.1)))

open scoped Classical in
noncomputable def blocks : List GuardKey :=
  (((Finset.univ.filter (ok p)).toList.map (erase p)).mergeSort
    fun x y => decide (order p x ≤ order p y))

noncomputable def number (l o k x : ℕ) := (blocks p).idxOf (l,o,k,x)

theorem count_le : (blocks p).length ≤ p.guardBound := by
  classical
  unfold blocks
  rw [List.length_mergeSort,List.length_map,Finset.length_toList]
  refine (Finset.card_filter_le _ _).trans ?_
  simp only [GuardBox, Bits, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Profile.guardBound]
  exact le_of_eq (by ac_rfl)

variable [Layout p]

theorem mem {l o k x : ℕ} (hl : l < p.r) (ho : o < p.owners l)
    (hk : k < p.g) (hx : x < 2^p.depth k) : (l,o,k,x) ∈ blocks p := by
  classical
  let v : GuardBox p := (⟨l,hl⟩, ⟨o,ho.trans_le (p.owners_le l)⟩, ⟨k,hk⟩,
    ⟨x,hx.trans_le (Nat.pow_le_pow_right (by decide) (p.depth_le k))⟩)
  unfold blocks
  rw [List.mem_mergeSort,List.mem_map]
  exact ⟨v,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,hx⟩),rfl⟩

theorem number_lt {l o k x : ℕ} (hl : l < p.r) (ho : o < p.owners l)
    (hk : k < p.g) (hx : x < 2^p.depth k) : number p l o k x < (blocks p).length :=
  List.idxOf_lt_length_of_mem (mem p hl ho hk hx)

theorem number_inj {l o k x l' o' k' x' : ℕ} (hl : l < p.r) (ho : o < p.owners l)
    (hk : k < p.g) (hx : x < 2^p.depth k)
    (he : number p l o k x = number p l' o' k' x') : (l,o,k,x) = (l',o',k',x') :=
  (List.idxOf_inj (mem p hl ho hk hx)).mp he

theorem guard_size : (blocks p).length * p.width ≤ maxBytes :=
  (Nat.mul_le_mul_right _ (count_le p)).trans Layout.expansion

theorem chain_size : p.z * p.width ≤ maxBytes := by
  have hz := Layout.chains (p := p)
  have hh := Layout.bitsMax (p := p)
  have hw : p.width ≤ 32 := by unfold Profile.width; omega
  exact (Nat.mul_le_mul hz hw).trans (by decide)

theorem guard_fit {l o k x : ℕ} (hl : l < p.r) (ho : o < p.owners l)
    (hk : k < p.g) (hx : x < 2^p.depth k) :
    (number p l o k x + 1) * p.width ≤ maxBytes :=
  (Nat.mul_le_mul_right _ (number_lt p hl ho hk hx)).trans (guard_size p)

theorem chain_fit {k : ℕ} (hk : k < p.z) : (k+1) * p.width ≤ maxBytes :=
  (Nat.mul_le_mul_right _ hk).trans (chain_size p)

end Expansion
end Graft
end
