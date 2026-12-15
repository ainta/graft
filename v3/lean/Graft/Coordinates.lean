module
public import Graft.Plan

@[expose] public section

/-!
# Coordinates used for resampling the comparison experiment

Changing a seed or a baseline oracle answer leaves every private
table unchanged. A hidden label may share an expansion with another
label, so independence at that point uses the checked slice separation.
-/

noncomputable section
namespace Graft
open Vault Expansion Pos
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ}

namespace World

variable (w : World p n) (u : Fin n)

def seedCell : Cell (World p n) Seed :=
  Cell.first.comp (Cell.first.comp (Cell.entry u))

def baseCell (q : Input p) : Cell (World p n) Answer :=
  Cell.second.comp (Cell.second.comp (Cell.entry q))

def privateCell : Cell (World p n) (Vault p n) := Cell.second.comp Cell.first

def row (k : Ticket p) : Cell (World p n) Answer :=
  privateCell.comp (Cell.entry (u,k))

def tagCell : Cell (World p n) DomainTag := (row u .derive).comp domain

def saltCell (m : Subject p) : Cell (World p n) Salt := (row u (.salt m)).comp salt

def labelCell (x : Vertex p) : Cell (World p n) (Label p) :=
  (row u (Ticket.source x).1).comp (Ticket.source x).2

def wordCell (i : LeafIndex p) : Cell (World p n) (Counter → Bits 256) :=
  privateCell.comp ((Cell.restrict (A := Answer) (fun c : Counter => (u,Ticket.word i c))
    (by intro c d he; exact (Ticket.word.inj (Prod.mk.inj he).2).2)).comp
      (Cell.family (fun _ => Cell.first)))

@[simp] theorem seed_read (s : Seed) : ((seedCell u).set w s).seeds u = s :=
  (seedCell u).read w s

theorem seed_else {v : Fin n} (h : v ≠ u) (s : Seed) :
    ((seedCell u).set w s).seeds v = w.seeds v :=
  Function.update_of_ne h _ _

@[simp] theorem seed_private (s : Seed) : ((seedCell u).set w s).K = w.K := rfl
@[simp] theorem seed_dummy (s : Seed) : ((seedCell u).set w s).dummy = w.dummy := rfl
@[simp] theorem seed_baseline (s : Seed) : ((seedCell u).set w s).H = w.H := rfl

@[simp] theorem base_read (q : Input p) (x : Answer) : ((baseCell q).set w x).H q = x :=
  (baseCell q).read w x

theorem base_else {q q' : Input p} (h : q' ≠ q) (x : Answer) :
    ((baseCell q).set w x).H q' = w.H q' :=
  Function.update_of_ne h _ _

@[simp] theorem base_private (q : Input p) (x : Answer) : ((baseCell q).set w x).K = w.K := rfl
@[simp] theorem base_dummy (q : Input p) (x : Answer) : ((baseCell q).set w x).dummy = w.dummy := rfl

theorem row_else {v : Fin n} {k k' : Ticket p} (h : (v,k') ≠ (u,k)) (x : Answer) :
    ((row u k).set w x).K (v,k') = w.K (v,k') := Function.update_of_ne h _ _

theorem subrow_else {A : Type} {v : Fin n} {k k' : Ticket p}
    (c : Cell Answer A) (h : (v,k') ≠ (u,k)) (x : A) :
    (((row u k).comp c).set w x).K (v,k') = w.K (v,k') := row_else w u h _

@[simp] theorem tag_read (t : DomainTag) : tag ((tagCell u).set w t).K u = t :=
  (tagCell u).read w t

theorem tag_else {v : Fin n} (h : v ≠ u) (t : DomainTag) :
    tag ((tagCell u).set w t).K v = tag w.K v := by
  rw [tag,tagCell,subrow_else _ _ _ (by simp [h])]
  rfl

@[simp] theorem salt_read (m : Subject p) (s : Salt) :
    saltFor ((saltCell u m).set w s).K u m = s := (saltCell u m).read w s

theorem salt_else {v : Fin n} {m m' : Subject p} (h : (v,m') ≠ (u,m)) (s : Salt) :
    saltFor ((saltCell u m).set w s).K v m' = saltFor w.K v m' := by
  have h' : (v,Ticket.salt (p := p) m') ≠ (u,.salt m) := by simpa using h
  rw [saltFor,saltCell,subrow_else _ _ _ h']
  rfl

@[simp] theorem label_read (x : Vertex p) (y : Label p) :
    labels ((labelCell u x).set w y).K u x.val = y := by
  rw [labels_valid _ _ x.property]
  exact (labelCell u x).read w y

theorem label_else {v : Fin n} (x : Vertex p) (z : Pos) (h : v ≠ u ∨ z ≠ x.val) (y : Label p) :
    labels ((labelCell u x).set w y).K v z = labels w.K v z := by
  by_cases hz : Valid p z
  · let z' : Vertex p := ⟨z,hz⟩
    rw [labels_valid _ _ hz,labels_valid _ _ hz]
    by_cases he : (v,(Ticket.source z').1) = (u,(Ticket.source x).1)
    · obtain ⟨rfl,hk⟩ := Prod.mk.inj he
      have hne : z' ≠ x := fun e => h.elim (fun hx => hx rfl)
        (fun hx => hx (congrArg (fun a : Vertex p => a.val) e))
      change (Ticket.source z').2.get
        (Function.update w.K (v,(Ticket.source x).1)
          ((Ticket.source x).2.set (w.K (v,(Ticket.source x).1)) y) (v,(Ticket.source z').1)) = _
      rw [he,Function.update_self,Ticket.source_sep hne hk]
    · rw [labelCell,subrow_else _ _ _ he]
  · rw [labels_outside _ _ hz,labels_outside _ _ hz]

@[simp] theorem label_tag (x : Vertex p) (y : Label p) (v : Fin n) :
    tag ((labelCell u x).set w y).K v = tag w.K v := by
  have h : (v,Ticket.derive (p := p)) ≠ (u,(Ticket.source x).1) :=
    fun he => (Ticket.source_ne x).1 (Prod.mk.inj he).2.symm
  rw [tag,labelCell,subrow_else _ _ _ h]
  rfl

theorem word_else (i : LeafIndex p) (a : Counter → Bits 256) (v : Fin n) (k : Ticket p)
    (h : ¬∃ c, (u, Ticket.word i c) = (v,k)) :
    ((wordCell u i).set w a).K (v,k) = w.K (v,k) := by
  simp only [wordCell,Cell.comp,privateCell,Cell.first,Cell.second,Cell.restrict,K,
    dite_eq_right h]

@[simp] theorem word_tag (i : LeafIndex p) (a : Counter → Bits 256) (v : Fin n) :
    tag ((wordCell u i).set w a).K v = tag w.K v := by
  rw [tag,word_else _ _ _ _ _ _ (by simp)]
  rfl

@[simp] theorem word_read (i : LeafIndex p) (a : Counter → Bits 256) :
    encoding ((wordCell u i).set w a).K u i = Search.first (fun j => decodeW p (a j)) := by
  apply congrArg Search.first
  funext j
  exact congrArg (decodeW p) (congrFun ((wordCell u i).read w a) j)

theorem word_other {v : Fin n} (hne : v ≠ u) (i : LeafIndex p) (a : Counter → Bits 256) :
    encoding ((wordCell u i).set w a).K v i = encoding w.K v i := by
  apply congrArg Search.first
  funext j
  rw [word,word_else _ _ _ _ _ _ (by simp [Ne.symm hne])]
  rfl

end World
end Graft
end
end
