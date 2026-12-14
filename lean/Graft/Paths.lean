module
public import Graft.Position

@[expose] public section

/-!
# Paths, branches and requested positions

All slot prefixes count bits from the root. The sibling of an index
flips its last bit without changing its parent.
-/

namespace Graft
open scoped Classical

def sibling (x : ℕ) := if x%2 = 0 then x+1 else x-1

@[simp] theorem sibling_div (x : ℕ) : sibling x / 2 = x / 2 := by
  unfold sibling; split <;> omega

@[simp] theorem sibling_ne (x : ℕ) : sibling x ≠ x := by
  unfold sibling; split <;> omega

theorem sibling_of_branch {x y : ℕ} (hp : x/2 = y/2) (hn : x ≠ y) : x = sibling y := by
  unfold sibling; split <;> omega

theorem sibling_lt {x d : ℕ} (hx : x < 2^(d+1)) : sibling x < 2^(d+1) := by
  rw [pow_succ] at hx ⊢
  unfold sibling; split <;> omega

theorem shift_parent (x k : ℕ) : x / 2^(k+1) = x / 2^k / 2 := by
  rw [Nat.div_div_eq_div_mul,pow_succ]

theorem shift_lt {x n : ℕ} (hx : x < 2^n) {k : ℕ} (h : k ≤ n) :
    x / 2^k < 2^(n-k) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel h]
  exact hx

variable (p : Profile)

theorem prefix_lt (x : Slot p) {d : ℕ} (h : d ≤ p.L) : slotPrefix p x d < 2^d := by
  unfold slotPrefix
  rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.add_sub_of_le h]
  exact x.isLt

@[simp] theorem prefix_root (x : Slot p) : slotPrefix p x 0 = 0 :=
  Nat.div_eq_of_lt x.isLt

@[simp] theorem prefix_last (x : Slot p) : slotPrefix p x p.L = x.val := by
  simp [slotPrefix]

theorem prefix_parent (x : Slot p) {d : ℕ} (h : d < p.L) :
    slotPrefix p x (d+1) / 2 = slotPrefix p x d := by
  unfold slotPrefix
  rw [← shift_parent,show p.L-(d+1)+1 = p.L-d by omega]

theorem prefix_down (x : Slot p) {d : ℕ} (hd : 0 < d) (h : d ≤ p.L) :
    slotPrefix p x (d-1) = slotPrefix p x d / 2 := by
  rw [← prefix_parent p x (d := d-1) (by omega),Nat.sub_add_cancel hd]

theorem round_owner_lt (s : Selection p) (l : Fin p.r) :
    owner p s l < p.owners l.val := by
  unfold owner Profile.owners
  split <;> exact Fin.isLt _

def group (a : Challenge p) : ℕ := a.1.val / 2^p.b

theorem group_lt [Layout p] (a : Challenge p) : group p a < 2^p.a :=
  shift_lt a.1.isLt (le_of_lt Layout.upper)

def digit (t : Entry p) (k : ℕ) : ℕ :=
  if h : k < p.L+p.g then (t.2.val ⟨k,h⟩).val else 0

@[simp] theorem digit_fin (t : Entry p) (k : Coord p) :
    digit p t k.val = (t.2.val k).val := dite_eq_left k.isLt

theorem digit_le (t : Entry p) (k : ℕ) : digit p t k ≤ p.bound k := by
  unfold digit Profile.bound
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · exact le_rfl

def wd (v : WotsWord p) (k : ℕ) : ℕ :=
  if h : k < p.z then (v.val ⟨k,h⟩).val else 0

@[simp] theorem wd_fin (v : WotsWord p) (k : Fin p.z) :
    wd p v k.val = (v.val k).val := dite_eq_left k.isLt

theorem wd_le (v : WotsWord p) (k : ℕ) : wd p v k ≤ p.wmax k := by
  unfold wd Profile.wmax
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · exact le_rfl

namespace Pos

def edgeAt (a : Challenge p) (l : Fin p.r) (d : ℕ) :=
  node a.1.val l.val (owner p a.2 l) (d+1)
    (sibling (slotPrefix p (a.2.2 l).1 (d+1))) (digit p (a.2.2 l) d)

def guardAt (a : Challenge p) (l : Fin p.r) (k : ℕ) :=
  guard a.1.val l.val (owner p a.2 l) k
    (slotPrefix p (a.2.2 l).1 (p.depth k)) (digit p (a.2.2 l) (p.L+k))

def request (a : Challenge p) (l : Fin p.r) (k : Coord p) : Pos :=
  if k.val < p.L then edgeAt p a l k.val else guardAt p a l (k.val-p.L)

def ownerPath (a : Challenge p) (h : Fin p.u) :=
  combined a.1.val h.val (sibling (a.2.1.val / 2^h.val))

def bottomPath (a : Challenge p) (h : Fin p.b) :=
  bottom p h.val (sibling (a.1.val / 2^h.val))

def upperPath (a : Challenge p) (h : Fin p.a) :=
  top h.val (sibling (group p a / 2^h.val))

def wotsAt (i : ℕ) (v : WotsWord p) (k : Fin p.z) : Pos :=
  .chain i k.val (v.val k).val

theorem valid_owned (a : Challenge p) (l : Fin p.r) :
    Owned p a.1.val l.val (owner p a.2 l) :=
  ⟨a.1.isLt, l.isLt, round_owner_lt p a.2 l⟩

theorem valid_edgeAt (a : Challenge p) (l : Fin p.r) {d : ℕ} (h : d < p.L) :
    Valid p (edgeAt p a l d) := by
  exact ⟨valid_owned p a l,h,sibling_lt (prefix_lt p _ h),by
    rw [Profile.edge_succ]; exact digit_le _ _ _⟩

theorem valid_wotsAt {i : ℕ} (hi : i < 2^p.a) (v : WotsWord p) (k : Fin p.z) :
    Valid p (wotsAt p i v k) :=
  ⟨hi,k.isLt,by rw [Profile.wmax_fin]; exact Nat.le_of_lt_succ (v.val k).isLt⟩

theorem sibling_shift_lt {x n h : ℕ} (hx : x < 2^n) (hh : h < n) :
    sibling (x / 2^h) < 2^(n-h) := by
  have hb := shift_lt hx (le_of_lt hh)
  rw [show n-h = n-h-1+1 by omega] at hb ⊢
  exact sibling_lt hb

variable [Layout p]

theorem valid_guardAt (a : Challenge p) (l : Fin p.r) {k : ℕ} (h : k < p.g) :
    Valid p (guardAt p a l k) :=
  ⟨valid_owned p a l,h,prefix_lt p _ (p.depth_le k),digit_le p _ _⟩

theorem valid_request (a : Challenge p) (l : Fin p.r) (k : Coord p) :
    Valid p (request p a l k) := by
  unfold request
  split
  · exact valid_edgeAt p a l (by assumption)
  · exact valid_guardAt p a l (by have := k.isLt; omega)

theorem valid_ownerPath (a : Challenge p) (h : Fin p.u) : Valid p (ownerPath p a h) :=
  valid_combined p a.1.isLt (le_of_lt h.isLt) (sibling_shift_lt a.2.1.isLt h.isLt)

theorem valid_bottomPath (a : Challenge p) (h : Fin p.b) : Valid p (bottomPath p a h) :=
  valid_bottom p (le_of_lt h.isLt) (sibling_shift_lt a.1.isLt (h.isLt.trans Layout.upper))

theorem valid_upperPath (a : Challenge p) (h : Fin p.a) : Valid p (upperPath p a h) :=
  valid_top p (le_of_lt h.isLt) (sibling_shift_lt (group_lt p a) h.isLt)

end Pos
end Graft
end
