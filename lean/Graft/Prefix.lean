module
public import Graft.Related

@[expose] public section

/-!
# Stability of an adaptive public query

Related worlds agree on all candidate tests and on every returned row
at earlier operations. The replay lemma then preserves the chosen public
query and the exact list of all earlier operations.
-/

noncomputable section
namespace Graft
open Vault Pos
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ}
variable {w w' : World p n} {P Q : Past p n}

namespace Related

variable (h : Related w w' P)
include h

theorem candidate (q : Input p) (k : Key p n) :
    w'.candidate P q k ↔ w.candidate P q k := by
  cases q <;> simp only [World.candidate]
  case hash t b =>
    simp only [h.tags,h.visible]
    constructor <;> rintro ⟨hk,ht,hb,hv⟩
    · exact ⟨hk,ht,(Dag.prescribed_congr _ _ b.1
        (fun v hx => h.points k.1 v (hv v hx))).symm.trans hb,hv⟩
    · exact ⟨hk,ht,(Dag.prescribed_congr _ _ b.1
        (fun v hx => h.points k.1 v (hv v hx))).trans hb,hv⟩
  case encode =>
    simp only [h.tags,h.child,h.vec]
  case trial key m r c =>
    simp only [h.key,h.assign,h.route_eq]
    constructor <;> rintro ⟨j,hj,hp,hs,ha,hac⟩
    · exact ⟨j,hj,hp,(h.salts k.1 m (assignment_mem _ _ _ ha)).symm.trans hs,ha,hac⟩
    · exact ⟨j,hj,hp,(h.salts k.1 m (assignment_mem _ _ _ ha)).trans hs,ha,hac⟩

theorem candidate_value {q : Input p} {k : Key p n} (hc : w.candidate P q k) :
    w'.K k = w.K k := by
  obtain ⟨u,k⟩ := k
  cases q <;> simp only [World.candidate] at hc
  case hash t b =>
    obtain ⟨rfl,_,_,hv⟩ := hc
    exact h.nodes u b.1 (visible_closed b.1.property.1 b.1.property.2 hv)
  case encode i x c =>
    obtain ⟨rfl,_⟩ := hc
    exact h.words u i c
  case trial c =>
    obtain ⟨j,rfl,_⟩ := hc
    exact h.trials u j c

theorem reply (q : Input p) (hb : w'.H q = w.H q) :
    w'.reply P q = w.reply P q := by
  have eq : w'.candidate P q = w.candidate P q := funext fun k => propext (h.candidate q k)
  unfold World.reply
  rw [eq]
  split
  · rename_i hc
    exact h.candidate_value hc.choose_spec
  · exact hb

theorem earlier : Across P (fun R x => Game.shadow w' R x = Game.shadow w R x) := by
  intro R x hx
  cases x with
  | inl q =>
    have hb := h.baseline q (call_mem.mpr (prefix_member hx))
    exact (h.mono (prefix_before hx)).reply q hb
  | inr r =>
    obtain ⟨u,m⟩ := r
    exact h.signature u m hx

theorem next (a : Strategy p n) {q : Input p}
    (hx : P ++ [.inl q] <+: Game.trace a w) :
    P ++ [.inl q] <+: Game.trace a w' := by
  rw [Game.trace,Game.compareRun,h.public_eq]
  exact Play.until_query _ (by simp) hx h.earlier

end Related
end Graft
end
end
