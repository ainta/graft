module
public import Graft.Codec
public import Proof.Generic.DigestBytes

@[expose] public section

/-!
# Big-endian fields and independent slices of an expansion

Every label occupies an integral number of bytes inside a hash input.
The low padding bits are zero. All projections used to read fresh labels,
the public prefix, salts and prehashes are coordinates of the full oracle
output. The disjointness lemma is used for the two secret expansions.
-/

namespace Graft

open leanSphincs.Transfer
open scoped Classical

abbrev Octets (n : ℕ) := Fin n → UInt8
abbrev Bytes := List UInt8
abbrev PackedLimit (limit : ℕ) := (n : Fin limit) × Octets n.val
abbrev Message := PackedLimit 256 × PackedLimit (2^32)

def Profile.width (p : Profile) := (p.bits + 7) / 8

theorem Profile.fits (p : Profile) : p.bits ≤ 8 * p.width := by
  unfold Profile.width; omega

namespace Bytes

/-- The first octet is the most significant one. -/
def big (n : ℕ) : Octets n ≃ Bits (8*n) :=
  (Equiv.arrowCongr Fin.revPerm uInt8EquivFin).trans
    (finFunctionFinEquiv.trans (finCongr (show 256^n = 2^(8*n) by rw [pow_mul]; rfl)))

def vector (n : ℕ) : Vector UInt8 n ≃ Octets n := arrayVectorEquivFin _ _

def digest : DigestBytes ≃ Bits 256 := (vector 32).trans (big 32)

def pack (n : ℕ) (x : Bits (8*n)) : Bytes := List.ofFn ((big n).symm x)

@[simp] theorem pack_length (n : ℕ) (x : Bits (8*n)) : (pack n x).length = n :=
  List.length_ofFn

theorem pack_injective (n : ℕ) : Function.Injective (pack n) :=
  fun _ _ h => (big n).symm.injective (List.ofFn_injective h)

/-- Split off the leading bits. -/
def split {n k : ℕ} (h : k ≤ n) : Bits n ≃ Bits k × Bits (n-k) :=
  (finCongr (show 2^n = 2^k * 2^(n-k) by rw [← pow_add, Nat.add_sub_of_le h])).trans
    finProdFinEquiv.symm

def leading {n k : ℕ} (h : k ≤ n) : Cell (Bits n) (Bits k) :=
  (Cell.through (split h)).comp Cell.first

def label (p : Profile) (x : Label p) : Bytes :=
  pack p.width ((split p.fits).symm (x,0))

@[simp] theorem label_length (p : Profile) (x : Label p) :
    (label p x).length = p.width := pack_length _ _

theorem label_injective (p : Profile) : Function.Injective (label p) :=
  fun _ _ h => (Prod.mk.inj ((split p.fits).symm.injective (pack_injective _ h))).1

def labels (p : Profile) (xs : List (Label p)) : Bytes := xs.flatMap (label p)

@[simp] theorem labels_length (p : Profile) (xs : List (Label p)) :
    (labels p xs).length = xs.length * p.width := by
  induction xs with
  | nil => simp [labels]
  | cons x xs ih =>
    simp only [labels, List.flatMap_cons, List.length_append, label_length,
      List.length_cons, Nat.succ_mul] at ih ⊢
    omega

theorem labels_injective (p : Profile) (positive : 0 < p.bits) : Function.Injective (labels p) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    have hl := congrArg List.length h
    simp only [labels_length, List.length_nil, zero_mul] at hl
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hw : 0 < p.width := by unfold Profile.width; omega
      exact False.elim (Nat.ne_of_lt (Nat.mul_pos (Nat.succ_pos _) hw) hl)
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil =>
      have hl := congrArg List.length h
      simp only [labels_length, List.length_nil, zero_mul] at hl
      have hw : 0 < p.width := by unfold Profile.width; omega
      exact False.elim (Nat.ne_of_lt (Nat.mul_pos (Nat.succ_pos _) hw) hl.symm)
    | cons y ys =>
      have hh := List.append_inj (show label p x ++ labels p xs = label p y ++ labels p ys from h)
        (by simp)
      rw [label_injective _ hh.1, ih hh.2]

def payload {n : ℕ} (x : PackedLimit n) : Bytes := List.ofFn x.2

@[simp] theorem payload_length {n : ℕ} (x : PackedLimit n) : (payload x).length = x.1.val :=
  List.length_ofFn

theorem payload_injective {n : ℕ} : Function.Injective (@payload n) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have h : i = j := Fin.ext (by simpa only [payload_length] using congrArg List.length he)
  subst j
  exact congrArg (Sigma.mk i) (List.ofFn_injective he)

/-- The mode byte and one-byte context length precede the context and message. -/
def message (m : Message) : Bytes :=
  0 :: UInt8.ofFin m.1.1 :: (payload m.1 ++ payload m.2)

theorem message_injective : Function.Injective message := by
  intro x y h
  obtain ⟨_,h'⟩ := List.cons.inj h
  obtain ⟨hi,hxy⟩ := List.cons.inj h'
  have hlen : x.1.1 = y.1.1 := congrArg UInt8.toFin hi
  have he := List.append_inj hxy (by simp [hlen])
  exact Prod.ext (payload_injective he.1) (payload_injective he.2)

theorem message_size (m : Message) :
    (message m).length = 2 + m.1.1.val + m.2.1.val := by
  simp only [message, List.length_cons, List.length_append, payload_length]
  omega

end Bytes

namespace Expansion

/-- The maximum output in the two-oracle experiment. -/
def maxBytes := 2^24

abbrev Xof := Octets maxBytes
abbrev Answer := Bits 256 × Xof

variable {d w n : ℕ}

def atByte (h : d+w ≤ n) (i : Fin w) : Fin n := ⟨d+i.val,by omega⟩

theorem atByte_inj (h : d+w ≤ n) : Function.Injective (atByte h) :=
  fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

noncomputable def part (h : d+w ≤ n) : Cell (Octets n) (Octets w) :=
  Cell.restrict (atByte h) (atByte_inj h)

@[simp] theorem part_get (h : d+w ≤ n) (x : Octets n) (i : Fin w) :
    (part h).get x i = x (atByte h i) := rfl

theorem part_set_elsewhere (h : d+w ≤ n) (x : Octets n) (a : Octets w) (j : Fin n)
    (hj : j.val < d ∨ d+w ≤ j.val) : (part h).set x a j = x j := by
  have hne : ¬∃ i, atByte h i = j := by
    rintro ⟨i,rfl⟩
    simp only [atByte] at hj
    omega
  simp only [part,Cell.restrict,dite_eq_right hne]

/-- Numbering disjoint byte blocks of one secret expansion. -/
noncomputable def chunk (p : Profile) (j : ℕ) (h : (j+1)*p.width ≤ maxBytes) :
    Cell Answer (Label p) :=
  let hb : j*p.width + p.width ≤ maxBytes := by simpa only [Nat.succ_mul] using h
  Cell.second.comp ((part hb).comp ((Cell.through (Bytes.big p.width)).comp (Bytes.leading p.fits)))

theorem chunk_separate (p : Profile) {i j : ℕ} (hi : (i+1)*p.width ≤ maxBytes)
    (hj : (j+1)*p.width ≤ maxBytes) (hne : i ≠ j) (x : Answer) (v : Label p) :
    (chunk p i hi).get ((chunk p j hj).set x v) = (chunk p i hi).get x := by
  have hb : j*p.width + p.width ≤ maxBytes := by simpa only [Nat.succ_mul] using hj
  have ha : i*p.width + p.width ≤ maxBytes := by simpa only [Nat.succ_mul] using hi
  have key (a : Octets p.width) : (part ha).get ((part hb).set x.2 a) = (part ha).get x.2 := by
    funext k
    rw [part_get,part_get]
    apply part_set_elsewhere
    rcases lt_or_gt_of_ne hne with h|h
    · left
      have := Nat.mul_le_mul_right p.width h
      rw [Nat.succ_mul] at this
      simp only [atByte]
      omega
    · right
      have := Nat.mul_le_mul_right p.width h
      rw [Nat.succ_mul] at this
      simp only [atByte]
      omega
  simp only [chunk,Cell.comp,Cell.second,key]

noncomputable def block (n : ℕ) (h : n ≤ maxBytes) : Cell Answer (Bits (8*n)) :=
  Cell.second.comp ((part (d := 0) (w := n) (n := maxBytes) (by omega)).comp
    (Cell.through (Bytes.big n)))

noncomputable def salt : Cell Answer Salt := block 24 (by decide)
set_option exponentiation.threshold 512 in
noncomputable def pre : Cell Answer Prehash := block 48 (by decide)
def domain : Cell Answer DomainTag := Cell.first.comp (Bytes.leading (by decide))
def node (p : Profile) (h : p.bits ≤ 256) : Cell Answer (Label p) :=
  Cell.first.comp (Bytes.leading h)

end Expansion

end Graft
end
