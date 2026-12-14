module
public import Graft.Reduction
public import Graft.Coordinates

@[expose] public section

/-!
# Indistinguishability up to a selected public query

The hypotheses of `Related` concern individual coordinates, all at a
fixed trace prefix. In particular, only labels visible at that prefix
and salts for previously requested subjects need to be preserved.
-/

noncomputable section
namespace Graft
open Pos Vault
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ}

structure Related (w w' : World p n) (P : Past p n) : Prop where
  subjects : ∀ msg, eval w'.H (subject msg) = eval w.H (subject msg)
  tags : ∀ u, tag w'.K u = tag w.K u
  words : ∀ u i c, w'.K (u,.word i c) = w.K (u,.word i c)
  trials : ∀ u j c, w'.K (u,.route j c) = w.K (u,.route j c)
  dummies : w'.dummy = w.dummy
  points : ∀ u x, w.visible P u x → labels w'.K u x = labels w.K u x
  nodes : ∀ u v, w.visible P u v.val → w'.K (u,.node v) = w.K (u,.node v)
  salts : ∀ u m, m ∈ (book w.H P u).val → saltFor w'.K u m = saltFor w.K u m
  baseline : ∀ q ∈ calls P, w'.H q = w.H q

namespace Related

variable {w w' : World p n} {P Q : Past p n}

theorem mono (h : Related w w' P) (hq : Q <+: P) : Related w w' Q where
  subjects := h.subjects
  tags := h.tags
  words := h.words
  trials := h.trials
  dummies := h.dummies
  points u _ hv := h.points _ _ (w.visible_mono u hq hv)
  nodes u _ hv := h.nodes _ _ (w.visible_mono u hq hv)
  salts u _ hm := h.salts _ _ ((book_mono w.H u hq).subset hm)
  baseline _ hm := h.baseline _ (call_mem.mpr (hq.subset (call_mem.mp hm)))

variable (h : Related w w' P)
include h

theorem books (Q : Past p n) (u : Fin n) : book w'.H Q u = book w.H Q u :=
  book_congr u Q (fun m _ => h.subjects m)

theorem assign (Q : Past p n) : assignment w'.H Q = assignment w.H Q :=
  assignment_congr Q h.subjects

theorem slots (Q : Past p n) (u : Fin n) (msg : Tx p) :
    slot w'.H Q u msg = slot w.H Q u msg := by
  rw [slot,slot,h.books,h.subjects]

theorem vec (u : Fin n) : word w'.K u = word w.K u := by
  funext i c
  rw [word,word,h.words]

theorem codes_eq (u : Fin n) : encoding w'.K u = encoding w.K u := by
  funext i
  unfold encoding
  rw [h.vec]

theorem route_eq (u : Fin n) : route w'.K u = route w.K u := by
  funext j c
  rw [route,route,h.trials]

theorem pad (u : Fin n) : w'.pad u = w.pad u := by
  funext j
  rw [World.pad,World.pad,h.route_eq,h.dummies]

theorem hist (Q : Past p n) (u : Fin n) : w'.hist Q u = w.hist Q u := by
  apply List.ext_getElem
  · simp only [World.hist,List.length_ofFn,h.books]
  · intros
    simp only [World.hist,List.getElem_ofFn,h.pad]

theorem visible (Q : Past p n) (u : Fin n) (x : Pos) :
    w'.visible Q u x ↔ w.visible Q u x := by
  rw [World.visible,World.visible,h.hist,h.codes_eq]

theorem unseen (Q : Past p n) (u : Fin n) (b : Block p) :
    w'.unseen Q u b = w.unseen Q u b := by
  simp only [World.unseen,h.visible]

theorem child (u : Fin n) (i : LeafIndex p) :
    Vault.child w'.K u i = Vault.child w.K u i :=
  h.points u _ (visible_encoded _)

theorem key (u : Fin n) : pk w'.K u = pk w.K u := by
  unfold pk publicKey
  rw [h.tags,h.points u _ visible_root]

theorem public_eq : pk w'.K = pk w.K := funext h.key

theorem fields (u : Fin n) (r : Salt) (c j : Counter) (a : Challenge p) (y : WotsWord p)
    (ha : a ∈ w.hist P u) (hy : encoding w.K u (leafIndex a) = some (j,y)) :
    signFields (labels w'.K u) r c a j y = signFields (labels w.K u) r c a j y := by
  have hw : codes (encoding w.K u) (group p a) = some y := by
    change codes _ (leafIndex a).val = _
    rw [codes_index,hy]; rfl
  exact Signature.ext rfl rfl rfl
    (funext fun l => funext fun k => h.points u _ (visible_request ha l k))
    (funext fun i => h.points u _ (visible_combined _ _ _))
    (funext fun i => h.points u _ (visible_bottom _ _))
    (funext fun k => h.points u _ (visible_wots ha hw k))
    (funext fun i => h.points u _ (visible_top _ _))

theorem signature (u : Fin n) (msg : Tx p)
    (hq : Q ++ [.inr (u,msg)] <+: P) :
    signed w'.K u (eval w'.H (subject msg)) (slot w'.H Q u msg) =
      signed w.K u (eval w.H (subject msg)) (slot w.H Q u msg) := by
  have hm := assignment_later w.H Q u msg hq
  have hs := h.salts u _ (assignment_mem w.H P u hm)
  have hacc : accepted w'.K u = accepted w.K u := by
    funext j
    unfold accepted
    rw [h.route_eq]
  rw [signed,signed,h.slots,h.subjects,h.codes_eq,hacc,hs]
  cases hr : accepted w.K u (slot w.H Q u msg) with
  | none => simp [emitted]
  | some z =>
    obtain ⟨c,a⟩ := z
    rw [emitted_some,emitted_some]
    cases hy : encoding w.K u (leafIndex a) with
    | none => rfl
    | some v =>
      obtain ⟨j,y⟩ := v
      exact congrArg some (h.fields u _ c j a y (w.hist_active P u hm hr) hy)

end Related
end Graft
end
end
