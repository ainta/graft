module
public import Graft.LocalCDF

@[expose] public section

/-! The joint cumulative distribution of the largest offers and the two visit counts. -/

noncomputable section
namespace Graft.Local

open PathMean leanSphincs.MultiUser.Cover
open scoped Classical

variable {p : Profile} {s v w d : ℕ}

def conditioned (S : Visitors s) (x : Slot p) (Y : Entry p → Prop) (v w : ℕ) (C : Column p s) :=
  visits S C x = v ∧ (matching Y S C).card = w

theorem match_slot (x : Slot p) (S : Visitors s) (C : Column p s) :
    (matching (fun u : Entry p => u.1 = x) S C).card = visits S C x := by
  unfold visits
  refine congrArg Finset.card ?_
  ext i
  simp [atSlot]

theorem selected_iff (S : Visitors s) (x : Slot p) (Y : Entry p → Prop)
    (m : Box p) (C : Column p s) :
    selected (allowed x m) (fun u => u.1 = x) Y S v w C ↔
      ceiling S C x ≤ m ∧ conditioned S x Y v w C := by
  simp only [selected,conditioned,ceiling_le,allowed,match_slot]

variable [Terminal p]

theorem cdf (S : Visitors s) (x : Slot p) (Y : Entry p → Prop)
    (sep : ∀ u : Entry p, u.1 = x → ¬Y u) (z : Box p → ℕ)
    (hz : ∀ m, mass (fun u => allowed x m u ∧ Y u) = z m)
    (hle : v+w ≤ S.card) (m : Box p) :
    mean (fun C : Column p s => ind (ceiling S C x ≤ m ∧ conditioned S x Y v w C)) =
      ((multiplicity S.card v w *
          ways (count m) (z m) (off m-z m) S.card v w : ℕ) : ℝ) /
        ((2^p.L * n p : ℕ) : ℝ)^S.card := by
  have := inhabited_word p
  have h := multinomial (allowed x m) (fun u => u.1 = x) Y sep S v w hle
  simp only [selected_iff,card_entry,at_mass,mass_at,mass_else _ _ _ sep,hz] at h
  exact h

theorem no_other (x : Slot p) (m : Box p) :
    mass (fun u => allowed x m u ∧ False) = 0 := by simp [mass]

theorem other_slot {x y : Slot p} (h : Splits x y d) (m : Box p) :
    mass (fun u => allowed x m u ∧ u.1 = y) = splitCount m d :=
  (at_mass x m y).trans (mass_split h m)

end Graft.Local
end
end
