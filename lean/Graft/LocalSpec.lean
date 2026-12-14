module

public import Graft.PathMean

@[expose] public section

/-! Interface between local counting and the route recurrences. -/
open leanSphincs.MultiUser.Cover
noncomputable section
namespace Graft.PathMean
variable {p : Profile} {s : ℕ}

/-- The two slots diverge at the children of their common prefix of length d. -/
def Splits (x y : Slot p) (d : ℕ) : Prop :=
  d < p.L ∧ slotPrefix p x d = slotPrefix p y d ∧
    slotPrefix p x (d+1) ≠ slotPrefix p y (d+1)

def visits (S : Visitors s) (C : Column p s) (x : Slot p) : ℕ :=
  (S ∩ atSlot C x).card

def atOne (S : Visitors s) (x : Slot p) (v : ℕ) (C : Column p s) : ℝ :=
  if visits S C x = v then wordPart S C x else 0

def atTwo (S : Visitors s) (x y : Slot p) (v w : ℕ) (C : Column p s) : ℝ :=
  if visits S C x = v ∧ visits S C y = w then wordPart S C x else 0

/-- Real upper bounds already include all multiplicities and denominators. -/
structure LocalTable where
  one : ℕ → ℕ → ℝ -- j, v
  pair : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ -- power, d, j, v, w

structure LocalLaw (p : Profile) (A : LocalTable) (J K : ℕ) : Prop where
  one : ∀ {s : ℕ} (S : Visitors s) (x : Slot p) (v : ℕ),
    S.card ≤ K → 0 < v → v ≤ S.card →
    mean (atOne S x v) ≤ A.one S.card v
  pair : ∀ {s : ℕ} (S : Visitors s) (x y : Slot p) (d k v w : ℕ),
    Splits x y d → (k = 1 ∨ k = 2) → S.card ≤ J → 0 < v → v + w ≤ S.card →
    mean (fun C => (atTwo S x y v w C)^k) ≤ A.pair k d S.card v w

end Graft.PathMean
end
