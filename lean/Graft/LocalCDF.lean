module
public import Graft.LocalOffer
public import Graft.LocalMultinomial

@[expose] public section

/-! Exact entry multiplicities for an upper grid point. -/

namespace Graft.Local

open PathMean leanSphincs.MultiUser.Cover
open scoped Classical

variable {p : Profile} {s d : ℕ} {x y : Slot p}

def edgeIndex (p : Profile) {d : ℕ} (hd : d < p.L) : Coord p :=
  ⟨d,hd.trans_le (Nat.le_add_right _ _)⟩

/-- Number of admissible words at a slot splitting at d. -/
def splitCount (m : Box p) (d : ℕ) :=
  if hd : d < p.L then
    if degrees m (edgeIndex p hd) = p.cap (edgeIndex p hd) then count (trim d m) else 0
  else 0

/-- Admissible entries at all off-diagonal slots. -/
def off (m : Box p) :=
  (List.ofFn (fun d : Fin p.L => 2^(p.L-1-d.val) * splitCount m d.val)).sum

theorem off_eq (m : Box p) :
    off m = ∑ d ∈ Finset.range p.L, 2^(p.L-1-d) * splitCount m d := by
  rw [off,List.sum_ofFn,← Fin.sum_univ_eq_sum_range]

theorem split_condition (h : Splits x y d) (m : Box p) (w : Word p) :
    offer x (y,w) ≤ m ↔
      degrees m (edgeIndex p h.1) = p.cap (edgeIndex p h.1) ∧ w.val ≤ trim d m := by
  constructor
  · intro ha
    constructor
    · let i := edgeIndex p h.1
      have hi : i.val = d := rfl
      have he := ha i
      rw [offer_split h,ite_eq_right (by omega),ite_eq_left hi] at he
      exact Nat.le_antisymm (degrees_le m i) he
    · intro i
      unfold trim
      split
      · rename_i hi
        have he := ha i
        rw [offer_split h,ite_eq_left hi] at he
        exact he
      · exact Fin.le_last _
  · rintro ⟨he,hw⟩ i
    rw [offer_split h]
    split
    · rename_i hi
      simpa only [trim,ite_eq_left hi] using hw i
    · split
      · rename_i hi
        obtain rfl : i = edgeIndex p h.1 := Fin.ext hi
        exact he.ge
      · exact Fin.zero_le _

noncomputable section

def allowed (x : Slot p) (m : Box p) (u : Entry p) := offer x u ≤ m

def slotMass (x : Slot p) (m : Box p) (y : Slot p) :=
  mass fun w : Word p => allowed x m (y,w)

theorem at_mass (x : Slot p) (m : Box p) (y : Slot p) :
    mass (fun u => allowed x m u ∧ u.1 = y) = slotMass x m y := by
  rw [mass,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y]
  · simp [slotMass,mass]
  · exact fun z _ hz => by simp [hz]
  · simp

theorem mass_partition {α : Type} [Fintype α] (G X Y : α → Prop) (sep : ∀ x, X x → ¬Y x) :
    mass G = mass (fun x => G x ∧ X x) + mass (fun x => G x ∧ Y x) +
      mass (fun x => G x ∧ ¬X x ∧ ¬Y x) := by
  simp only [mass,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : X x
  · simp [hx,sep x hx]
  · by_cases hy : Y x <;> simp [hx,hy]

variable [Terminal p]

theorem mass_under (m : Box p) : mass (fun w : Word p => w.val ≤ m) = count m := by
  rw [← card_under,mass]
  simp only [Under,Fintype.card_subtype,Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x.val ≤ m <;> simp [h]

theorem mass_at (x : Slot p) (m : Box p) : slotMass x m x = count m := by
  simp only [slotMass,allowed,offer_exact,mass_under]

theorem mass_split (h : Splits x y d) (m : Box p) : slotMass x m y = splitCount m d := by
  rw [splitCount,dite_eq_left h.1]
  unfold slotMass allowed
  split
  · rename_i he
    simp only [split_condition h,he,true_and,mass_under]
  · rename_i he
    simp [mass,split_condition h,he]

theorem mass_all (x : Slot p) (m : Box p) : mass (allowed x m) = count m + off m := by
  rw [mass,Fintype.sum_prod_type]
  change (∑ y, slotMass x m y) = _
  rw [sum_by_split x _ (splitCount m) (fun y d h => mass_split h m),mass_at,off_eq]
  simp only [smul_eq_mul]

theorem mass_else (x : Slot p) (m : Box p) (Y : Entry p → Prop)
    (sep : ∀ u : Entry p, u.1 = x → ¬Y u) :
    mass (fun u => allowed x m u ∧ u.1 ≠ x ∧ ¬Y u) =
      off m - mass (fun u => allowed x m u ∧ Y u) := by
  have h := mass_partition (allowed x m) (fun u => u.1 = x) Y sep
  rw [mass_all,at_mass,mass_at,add_assoc] at h
  rw [Nat.add_left_cancel h,Nat.add_sub_cancel_left]

end
end Graft.Local
end
