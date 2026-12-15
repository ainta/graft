module
public import Graft.Prefix

@[expose] public section

/-!
# The four resamplings preserving an earlier transcript

The comparison oracle does not use the seeds. An unused baseline
coordinate, a salt for an unrequested subject and a hidden vertex can
each be independently replaced. With GP5, processing a subject makes
no call to the baseline.
-/

noncomputable section
namespace Graft
open Vault Pos Expansion
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ}

theorem Ticket.node_source {v : Site p} {x : Vertex p}
    (he : Ticket.node v = (Ticket.source x).1) : v.val = x.val := by
  unfold Ticket.source at he
  split at he
  · contradiction
  · exact congrArg (fun z : Site p => z.val) (Ticket.node.inj he)

namespace Related

variable (w : World p n) (P : Past p n)

theorem seed (u : Fin n) (s : Seed) : Related w ((World.seedCell u).set w s) P where
  subjects _ := rfl
  tags _ := rfl
  words _ _ _ := rfl
  trials _ _ _ := rfl
  dummies := rfl
  points _ _ _ := rfl
  nodes _ _ _ := rfl
  salts _ _ _ := rfl
  baseline _ _ := rfl

theorem fresh (eth : p.eth) (q : Input p) (hq : q ∉ calls P) (a : Answer) :
    Related w ((World.baseCell q).set w a) P where
  subjects msg := by cases msg with
    | fixed => rfl
    | raw h _ => exact False.elim (h eth)
  tags _ := rfl
  words _ _ _ := rfl
  trials _ _ _ := rfl
  dummies := rfl
  points _ _ _ := rfl
  nodes _ _ _ := rfl
  salts _ _ _ := rfl
  baseline q' hq' := w.base_else (q := q) (q' := q') (fun e => hq (e ▸ hq')) a

theorem unsigned (u : Fin n) (m : Subject p) (hm : m ∉ (book w.H P u).val) (a : Salt) :
    Related w ((World.saltCell u m).set w a) P where
  subjects _ := rfl
  tags v := by
    rw [tag,World.saltCell,World.subrow_else _ _ _ (by simp)]
    rfl
  words _ _ _ := World.subrow_else w u _ (by simp) _
  trials _ _ _ := World.subrow_else w u _ (by simp) _
  dummies := rfl
  points v x _ := by
    by_cases hv : Valid p x
    · have hne := (Ticket.source_ne (p := p) ⟨x,hv⟩).2.1 m
      rw [labels_valid _ _ hv,labels_valid _ _ hv,World.saltCell,
        World.subrow_else _ _ _ (fun e => hne (Prod.mk.inj e).2)]
    · rw [labels_outside _ _ hv,labels_outside _ _ hv]
  nodes _ _ _ := World.subrow_else w u _ (by simp) _
  salts v m' h := by
    apply World.salt_else
    intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    contradiction
  baseline _ _ := rfl

theorem hidden (u : Fin n) (x : Vertex p) (hx : ¬w.visible P u x.val) (a : Label p) :
    Related w ((World.labelCell u x).set w a) P where
  subjects _ := rfl
  tags v := w.label_tag u x a v
  words _ i c :=
    World.subrow_else w u (Ticket.source x).2 (k := (Ticket.source x).1)
      (fun e => (Ticket.source_ne x).2.2.1 i c (Prod.mk.inj e).2.symm) a
  trials _ j c :=
    World.subrow_else w u (Ticket.source x).2 (k := (Ticket.source x).1)
      (fun e => (Ticket.source_ne x).2.2.2 j c (Prod.mk.inj e).2.symm) a
  dummies := rfl
  points v y hv := by
    apply w.label_else
    by_cases he : v = u
    · right
      subst v
      exact fun e => hx (e ▸ hv)
    · exact Or.inl he
  nodes v z hz := by
    apply World.subrow_else w u (Ticket.source x).2 (k := (Ticket.source x).1)
    intro he
    obtain ⟨rfl,hk⟩ := Prod.mk.inj he
    exact hx ((Ticket.node_source hk) ▸ hz)
  salts v m _ := by
    rw [saltFor,World.labelCell,World.subrow_else _ _ _
      (fun e => (Ticket.source_ne x).2.1 m (Prod.mk.inj e).2.symm)]
    rfl
  baseline _ _ := rfl

end Related
end Graft
end
end
