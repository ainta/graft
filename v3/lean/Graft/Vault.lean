module
public import Graft.Sign
public import Graft.Programming
public import Graft.Rate

@[expose] public section

/-!
# Private random coordinates

Every key gets independent rows in a finite random table. A structural
position uses one row, and a raw position uses one slice of a shared
row. Message trial rows are numbered by order of first use of distinct
subjects. The order is recovered from the transcript in the comparison
with the true random function.
-/

noncomputable section
namespace Graft

open Expansion Pos
open scoped Classical

inductive Ticket (p : Profile) [Layout p] where
  | derive
  | batch (b : Batch p)
  | node (v : Site p)
  | salt (m : Subject p)
  | word (i : LeafIndex p) (c : Counter)
  | route (j : Subject p) (c : Counter)
  deriving Fintype

abbrev Key (p : Profile) [Layout p] (n : ℕ) := Fin n × Ticket p
abbrev Vault (p : Profile) [Layout p] (n : ℕ) := Key p n → Answer
abbrev Seeds (n : ℕ) := Fin n → Seed
abbrev Dummies (p : Profile) (n : ℕ) := Fin n → Subject p → Challenge p
abbrev Extra (p : Profile) (n : ℕ) := Seeds n × Dummies p n
abbrev World (p : Profile) [Layout p] (n : ℕ) :=
  Program.Coins (Extra p n) (Key p n) (Input p) Answer

variable {p : Profile} [Layout p] {n : ℕ}

namespace Ticket

def height : Ticket p → ℕ
  | .derive => 0
  | .batch _ | .salt _ => 1
  | .node v => 2 + rank p v.val
  | .word _ c | .route _ c => 2^22 + c.val

def source (v : Vertex p) : Ticket p × Cell Answer (Label p) :=
  if h : Raw p v.val then
    let z : Origin p := ⟨v.val,v.property,h⟩
    (.batch (Origin.locate z).1, Origin.cell z)
  else (.node ⟨v.val,v.property,h⟩,digest p)

theorem source_height (v : Vertex p) : (source v).1.height ≤ 2 + rank p v.val := by
  unfold source
  split
  · simp [height]; omega
  · exact le_rfl

theorem source_lt (v : Vertex p) : (source v).1.height < 2^22 :=
  lt_of_le_of_lt (source_height v) (by have := rank_lt p v.property; omega)

theorem source_ne (v : Vertex p) :
    (source v).1 ≠ .derive ∧ (∀ m, (source v).1 ≠ .salt m) ∧
    (∀ i c, (source v).1 ≠ .word i c) ∧ (∀ j c, (source v).1 ≠ .route j c) := by
  unfold source
  split <;> simp

theorem source_sep {v w : Vertex p} (hne : v ≠ w) (he : (source v).1 = (source w).1)
    (x : Answer) (y : Label p) :
    (source v).2.get ((source w).2.set x y) = (source v).2.get x := by
  by_cases hv : Raw p v.val <;> by_cases hw : Raw p w.val
  · simp only [source,dite_eq_left hv,dite_eq_left hw,Ticket.batch.injEq] at he ⊢
    exact Origin.cell_separate (fun e => hne (Subtype.ext (congrArg (fun z : Origin p => z.val) e))) he x y
  · simp [source,hv,hw] at he
  · simp [source,hv,hw] at he
  · simp only [source,dite_eq_right hv,dite_eq_right hw,Ticket.node.injEq] at he
    exact False.elim (hne (Subtype.ext (congrArg (fun z : Site p => z.val) he)))

end Ticket

namespace Vault

variable (K : Vault p n) (u : Fin n)

def tag := domain.get (K (u,.derive))
def saltFor (m : Subject p) := salt.get (K (u,.salt m))
def labels (v : Pos) : Label p :=
  if hv : Valid p v then
    let z := Ticket.source (p := p) ⟨v,hv⟩
    z.2.get (K (u,z.1))
  else 0

theorem labels_valid {v : Pos} (hv : Valid p v) :
    labels K u v =
      (Ticket.source (p := p) ⟨v,hv⟩).2.get (K (u,(Ticket.source (p := p) ⟨v,hv⟩).1)) := by
  rw [labels,dite_eq_left hv]

theorem labels_origin (z : Origin p) :
    labels K u z.val = (Origin.cell z).get (K (u,.batch (Origin.locate z).1)) := by
  rw [labels_valid K u z.property.1]
  simp only [Ticket.source,dite_eq_left z.property.2]

theorem labels_site (z : Site p) :
    labels K u z.val = (digest p).get (K (u,.node z)) := by
  rw [labels_valid K u z.property.1]
  simp only [Ticket.source,dite_eq_right z.property.2]

@[simp] theorem labels_outside {v : Pos} (hv : ¬Valid p v) : labels K u v = 0 := by
  rw [labels,dite_eq_right hv]

def pk := publicKey (tag K u) (labels K u)
def child (i : LeafIndex p) := labels K u (encoded p i.val)
def word (i : LeafIndex p) (c : Counter) := decodeW p (K (u,.word i c)).1
def route (j : Subject p) (c : Counter) :=
  decode p ((trial p).get (K (u,.route j c)))

def encoding : Encoding p := fun i => Search.first (word K u i)
def accepted (j : Subject p) := Search.first (route K u j)

def signed (m j : Subject p) : Option (Signature p) :=
  emitted (labels K u) (encoding K u) (saltFor K u m) (accepted K u j)

end Vault

namespace World

variable (w : World p n)

abbrev seeds := w.1.1
abbrev dummy := w.1.2
abbrev K := w.2.1
abbrev H := w.2.2

end World
end Graft
end
end
