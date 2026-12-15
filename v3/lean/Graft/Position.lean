module
public import Graft.Bytes

@[expose] public section

/-!
# Positions of the GRAFT authentication graph

Tree nodes in a graph are addressed by their depth and horizontal
index. Levels in the two Merkle trees are instead heights above
their leaves, as in role 24. For every chain the last coordinate is
the number of steps still to be taken, with zero at the endpoint.
-/

namespace Graft
open scoped Classical

namespace Profile

variable (p : Profile)

def a := p.h - p.b
def owners (l : ℕ) := if l = 0 then 2^p.u else 2^p.L
def bound (k : ℕ) := if h : k < p.L+p.g then p.cap ⟨k,h⟩ else 0
def depth (k : ℕ) := if h : k < p.g then p.pos ⟨k,h⟩ else 0
def wmax (k : ℕ) := if h : k < p.z then p.W ⟨k,h⟩ else 0
def edge (d : ℕ) := if d = 0 then 0 else p.bound (d-1)
def guard (k : ℕ) := p.bound (p.L+k)

@[simp] theorem bound_fin (i : Coord p) : p.bound i.val = p.cap i :=
  dite_eq_left i.isLt

@[simp] theorem depth_fin (k : Fin p.g) : p.depth k.val = p.pos k :=
  dite_eq_left k.isLt

@[simp] theorem wmax_fin (k : Fin p.z) : p.wmax k.val = p.W k :=
  dite_eq_left k.isLt

@[simp] theorem edge_zero : p.edge 0 = 0 := rfl

@[simp] theorem edge_succ (d : ℕ) : p.edge (d+1) = p.bound d := by simp [edge]

def ownerBound := max (2^p.u) (2^p.L)
def capBound := Finset.univ.sup p.cap + 1
def guardBound := p.r * p.ownerBound * p.g * 2^p.L

end Profile

/-- Range constraints, independent of all oracle outputs. -/
class Layout (p : Profile) : Prop where
  height : p.h ≤ 31
  upper : p.b < p.h
  first : 0 < p.u
  firstMax : p.u ≤ 7
  layers : 0 < p.r
  layersMax : p.r < 256
  levels : 0 < p.L
  levelsMax : p.L ≤ 7
  digits : p.L+p.g ≤ 255
  depths : ∀ k : Fin p.g, p.pos k ≤ p.L
  terminal : ∃ k : Fin p.g, p.pos k = p.L
  small : ∀ i : Coord p, p.cap i < 256
  chains : p.z ≤ 255
  nonzero : 0 < p.T
  wsmall : ∀ i : Fin p.z, p.W i < 256
  bits : 0 < p.bits
  bitsMax : p.bits ≤ 256
  version : p.version < 256
  expansion : p.guardBound * p.width ≤ Expansion.maxBytes

namespace Profile

variable (p : Profile)

theorem owners_le (l : ℕ) : p.owners l ≤ p.ownerBound := by
  unfold owners ownerBound
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem bound_lt (k : ℕ) : p.bound k < p.capBound := by
  unfold bound capBound
  split
  · exact Nat.lt_succ_of_le (Finset.le_sup (f := p.cap) (Finset.mem_univ _))
  · exact Nat.succ_pos _

theorem edge_lt (d : ℕ) : p.edge d < p.capBound := by
  cases d with
  | zero => exact Nat.succ_pos _
  | succ d => rw [edge_succ]; exact p.bound_lt _

variable [Layout p]

theorem depth_le (k : ℕ) : p.depth k ≤ p.L := by
  unfold depth
  split
  · exact Layout.depths _
  · exact Nat.zero_le _

theorem owners_byte (l : ℕ) : p.owners l ≤ 128 := by
  exact (p.owners_le l).trans (max_le
    (Nat.pow_le_pow_right (by decide : 0<2) (Layout.firstMax (p := p)))
    (Nat.pow_le_pow_right (by decide : 0<2) (Layout.levelsMax (p := p))))

theorem bound_byte (k : ℕ) : p.bound k < 256 := by
  unfold bound
  split
  · exact Layout.small _
  · decide

theorem wmax_byte (k : ℕ) : p.wmax k < 256 := by
  unfold wmax
  split
  · exact Layout.wsmall _
  · decide

theorem edge_byte (d : ℕ) : p.edge d < 256 := by
  cases d with
  | zero => rw [edge_zero]; decide
  | succ d => rw [edge_succ]; exact p.bound_byte _

theorem a_pos : 0 < p.a := Nat.sub_pos_of_lt Layout.upper

theorem a_add : p.a + p.b = p.h := Nat.sub_add_cancel (le_of_lt Layout.upper)

end Profile

inductive Pos where
  /-- Secret guard chain of a graph. -/
  | guard (graph layer owner digit path left : ℕ)
  /-- A merge followed by its outgoing edge chain. -/
  | node (graph layer owner depth path left : ℕ)
  /-- A parent combining initial owners in a graph (role 14). -/
  | combine (graph height index : ℕ)
  /-- Bottom Merkle tree under one one-time key. -/
  | lower (height index : ℕ)
  /-- One-time chain point. -/
  | chain (leaf digit left : ℕ)
  /-- One-time public label, the hash of all endpoints. -/
  | leaf (index : ℕ)
  /-- Top Merkle parent. -/
  | upper (height index : ℕ)
  deriving DecidableEq, Repr

namespace Pos

variable (p : Profile)

def Owned (i l o : ℕ) : Prop := i < 2^p.h ∧ l < p.r ∧ o < p.owners l

def Valid : Pos → Prop
  | .guard i l o k x z => Owned p i l o ∧ k < p.g ∧ x < 2^(p.depth k) ∧ z ≤ p.guard k
  | .node i l o d x z => Owned p i l o ∧ d ≤ p.L ∧ x < 2^d ∧ z ≤ p.edge d
  | .combine i h x => i < 2^p.h ∧ 0 < h ∧ h ≤ p.u ∧ x < 2^(p.u-h)
  | .lower h x => 0 < h ∧ h ≤ p.b ∧ x < 2^(p.h-h)
  | .chain i k z => i < 2^p.a ∧ k < p.z ∧ z ≤ p.wmax k
  | .leaf i => i < 2^p.a
  | .upper h x => 0 < h ∧ h ≤ p.a ∧ x < 2^(p.a-h)

/-- Root of an owner tree, before combining the initial owners. -/
def start (i l o : ℕ) : Pos := .node i l o 0 0 0

def combined (i h x : ℕ) : Pos :=
  if h = 0 then start i 0 x else .combine i h x

def graph (i : ℕ) : Pos := combined i p.u 0

def bottom (h x : ℕ) : Pos :=
  if h = 0 then graph p x else .lower h x

def encoded (i : ℕ) : Pos := bottom p p.b i

def top (h x : ℕ) : Pos :=
  if h = 0 then .leaf x else .upper h x

def root : Pos := top p.a 0

/-- The guard endpoints of one node in increasing digit order. -/
def guards (i l o d x : ℕ) : List Pos :=
  (((List.range p.g).filter (fun k => p.depth k = d)).map fun k => .guard i l o k x 0)

def descend (i l o d x : ℕ) : List Pos :=
  if d < p.L then [.node i l o (d+1) (x*2) 0, .node i l o (d+1) (x*2+1) 0]
  else if l+1 < p.r then [start i (l+1) x] else []

def children : Pos → List Pos
  | .guard i l o k x z =>
      if z < p.guard k then [.guard i l o k x (z+1)] else []
  | .node i l o d x z =>
      if z < p.edge d then [.node i l o d x (z+1)]
      else guards p i l o d x ++ descend p i l o d x
  | .combine i h x => [combined i (h-1) (x*2), combined i (h-1) (x*2+1)]
  | .lower h x => [bottom p (h-1) (x*2), bottom p (h-1) (x*2+1)]
  | .chain i k z =>
      if z < p.wmax k then [.chain i k (z+1)] else []
  | .leaf i => (List.range p.z).map fun k => .chain i k 0
  | .upper h x => [top (h-1) (x*2), top (h-1) (x*2+1)]

/-- Starting points are read from secret expansions. -/
def Raw : Pos → Prop
  | .guard _ _ _ k _ z => z = p.guard k
  | .chain _ k z => z = p.wmax k
  | _ => False

theorem guards_mem {i l o d x : ℕ} {y : Pos} :
    y ∈ guards p i l o d x ↔
      ∃ k, k < p.g ∧ p.depth k = d ∧ y = .guard i l o k x 0 := by
  simp [guards,eq_comm,and_assoc]

theorem valid_start {i l o : ℕ} (h : Owned p i l o) : Valid p (start i l o) :=
  ⟨h, Nat.zero_le _, by simp, Nat.zero_le _⟩

theorem valid_top {h x : ℕ} (h₁ : h ≤ p.a) (h₂ : x < 2^(p.a-h)) :
    Valid p (top h x) := by
  unfold top
  split
  · rename_i hh; subst h; exact h₂
  · exact ⟨by omega,h₁,h₂⟩

theorem valid_root : Valid p (root p) := valid_top p le_rfl (by simp)

variable [Layout p]

theorem valid_combined {i h x : ℕ} (hi : i < 2^p.h) (h₁ : h ≤ p.u)
    (h₂ : x < 2^(p.u-h)) : Valid p (combined i h x) := by
  unfold combined
  split
  · rename_i hh; subst h
    exact valid_start p ⟨hi, Layout.layers, by simpa [Profile.owners] using h₂⟩
  · exact ⟨hi,by omega,h₁,h₂⟩

theorem valid_graph {i : ℕ} (h : i < 2^p.h) : Valid p (graph p i) :=
  valid_combined p h le_rfl (by simp)

theorem valid_bottom {h x : ℕ} (h₁ : h ≤ p.b) (h₂ : x < 2^(p.h-h)) :
    Valid p (bottom p h x) := by
  unfold bottom
  split
  · rename_i hh; subst h; exact valid_graph p h₂
  · exact ⟨by omega,h₁,h₂⟩

theorem valid_encoded {i : ℕ} (h : i < 2^p.a) : Valid p (encoded p i) :=
  valid_bottom p le_rfl h

theorem next_lt {n h x : ℕ} (hh : 0 < h) (hn : h ≤ n) (hx : x < 2^(n-h)) :
    x*2 + 1 < 2^(n-(h-1)) := by
  rw [show n-(h-1) = n-h+1 by omega, pow_succ]
  omega

theorem children_valid {v : Pos} (hv : Valid p v) {w : Pos}
    (hw : w ∈ children p v) : Valid p w := by
  cases v with
  | guard i l o k x z =>
    obtain ⟨hg,hk,hx,hz⟩ := hv
    simp only [children] at hw
    split at hw
    · obtain rfl := List.mem_singleton.mp hw
      exact ⟨hg,hk,hx,by omega⟩
    · contradiction
  | node i l o d x z =>
    obtain ⟨hg,hd,hx,hz⟩ := hv
    simp only [children] at hw
    split at hw
    · obtain rfl := List.mem_singleton.mp hw
      exact ⟨hg,hd,hx,by omega⟩
    · rcases List.mem_append.mp hw with hw|hw
      · obtain ⟨k,hk,hd',rfl⟩ := (guards_mem p).mp hw
        exact ⟨hg,hk,hd'.symm ▸ hx,Nat.zero_le _⟩
      · unfold descend at hw
        split at hw
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
          rcases hw with rfl|rfl <;> exact ⟨hg,by omega,by rw [pow_succ]; omega,Nat.zero_le _⟩
        · split at hw
          · obtain rfl := List.mem_singleton.mp hw
            have he : d = p.L := by omega
            apply valid_start
            exact ⟨hg.1,by omega,by simpa [Profile.owners,he] using hx⟩
          · contradiction
  | combine i h x =>
    obtain ⟨hi,hh,hu,hx⟩ := hv
    have hn := next_lt hh hu hx
    simp only [children,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> exact valid_combined p hi (by omega) (by omega)
  | lower h x =>
    obtain ⟨hh,hb,hx⟩ := hv
    have hn := next_lt hh (hb.trans (le_of_lt (Layout.upper (p := p)))) hx
    simp only [children,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> exact valid_bottom p (by omega) (by omega)
  | chain i k z =>
    obtain ⟨hi,hk,hz⟩ := hv
    simp only [children] at hw
    split at hw
    · obtain rfl := List.mem_singleton.mp hw
      exact ⟨hi,hk,by omega⟩
    · contradiction
  | leaf i =>
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
    exact ⟨hv,List.mem_range.mp hk,Nat.zero_le _⟩
  | upper h x =>
    obtain ⟨hh,ha,hx⟩ := hv
    have hn := next_lt hh ha hx
    simp only [children,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> exact valid_top p (by omega) (by omega)

end Pos
end Graft
end
