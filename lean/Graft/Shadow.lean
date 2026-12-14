module
public import Graft.Plan

@[expose] public section

/-!
# The comparison oracle

Public calls can read a private row only at a prescribed public input.
Secret expansions and salts are never looked up. For a structural hash
all the input positions must already be visible. For a message trial
the subject must already have been assigned a search slot. The oracle
is total, including on runs with colliding assignments.
-/

noncomputable section
namespace Graft
open Vault Pos
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ}

def Input.keySeed : Input p → Option Seed
  | .derive s | .salt _ s _ | .guards _ _ s | .wots _ _ s => some s
  | _ => none

abbrev Port (b : Block p) := Fin (children p b.1.val).length

def Block.pred (b : Block p) (j : Port b) : Vertex p :=
  ⟨(children p b.1.val).get j,children_valid p b.1.property.1 (List.get_mem _ _)⟩

namespace World

variable (w : World p n) (P : Past p n)

def candidate (q : Input p) (k : Key p n) : Prop :=
  match q with
  | .hash t b =>
      k.2 = .node b.1 ∧ tag w.K k.1 = t ∧ prescribed (labels w.K k.1) b.1 = b ∧
        ∀ v ∈ children p b.1.val, w.visible P k.1 v
  | .encode t i x c =>
      k.2 = .word i c ∧ tag w.K k.1 = t ∧ child w.K k.1 i = x ∧
        Search.Active (word w.K k.1 i) c
  | .trial key m r c =>
      ∃ j, k.2 = .route j c ∧ pk w.K k.1 = key ∧ saltFor w.K k.1 m = r ∧
        assignment w.H P k.1 j = some m ∧ Search.Active (route w.K k.1 j) c
  | _ => False

def reply (q : Input p) : Expansion.Answer :=
  if h : ∃ k, w.candidate P q k then w.K h.choose else w.H q

theorem candidate_place {P' : Past p n} (h : P <+: P') {q : Input p} {k : Key p n}
    (hc : w.candidate P q k) :
    Assign.place w.seeds (assignment w.H P') w.K k.1 k.2 = some q := by
  obtain ⟨u,k⟩ := k
  cases q <;> simp only [candidate] at hc
  case hash =>
    obtain ⟨rfl,rfl,hb,_⟩ := hc
    rw [Assign.place,hb]
  case encode =>
    obtain ⟨rfl,rfl,rfl,ha⟩ := hc
    exact Assign.active_word _ _ _ _ ha
  case trial =>
    obtain ⟨j,rfl,rfl,rfl,hm,ha⟩ := hc
    exact Assign.active_route _ _ _ _ (assignment_mono _ _ h hm) ha

variable (u : Fin n)

def unseen (b : Block p) := ∃ j : Port b, ¬w.visible P u (b.pred j).val

def keyGuess (q : Input p) := q.keySeed = some (w.seeds u)

def saltGuess : Input p → Prop
  | .trial key m r _ =>
    pk w.K u = key ∧ m ∉ (book w.H P u).val ∧ saltFor w.K u m = r
  | _ => False

def inputGuess : Input p → Prop
  | .hash t b => tag w.K u = t ∧ ∃ h : w.unseen P u b,
      labels w.K u (b.pred h.choose).val = b.2 h.choose
  | _ => False

/-- At most one hidden predecessor is tested per user and hash query. -/
theorem known_children (b : Block p)
    (hb : prescribed (labels w.K u) b.1 = b)
    (h : ¬w.inputGuess P u (.hash (tag w.K u) b)) :
    ∀ v ∈ children p b.1.val, w.visible P u v := by
  intro v hv
  by_contra hx
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hv
  have hu : w.unseen P u b := ⟨j,by unfold Block.pred; dsimp only; rw [hj]; exact hx⟩
  apply h
  refine ⟨rfl,hu,?_⟩
  obtain ⟨s,x⟩ := b
  have he : pointsAt (labels w.K u) (children p s.val) = x :=
    eq_of_heq (Sigma.mk.inj hb).2
  exact congrFun he hu.choose

def NoGuess (q : Input p) := ∀ v : Fin n,
  ¬w.keyGuess v q ∧ ¬w.saltGuess P v q ∧ ¬w.inputGuess P v q

theorem place_candidate {P' : Past p n} (h : P <+: P') {q : Input p} (hg : w.NoGuess P q)
    {k : Key p n}
    (hp : Assign.place w.seeds (assignment w.H P') w.K k.1 k.2 = some q) :
    w.candidate P q k := by
  obtain ⟨u,k⟩ := k
  have hm := Assign.match_of_place w.seeds (assignment w.H P') w.K u (k := k) (q := q) hp
  obtain ⟨hk,hs,hi⟩ := hg u
  cases q <;> simp only [Assign.Match] at hm
  case derive => exact False.elim (hk (congrArg some hm.2.symm))
  case guards => exact False.elim (hk (congrArg some hm.2.2.symm))
  case wots => exact False.elim (hk (congrArg some hm.2.2.symm))
  case salt => exact False.elim (hk (congrArg some hm.2.2.symm))
  case hash b =>
    obtain ⟨rfl,rfl,hb⟩ := hm
    exact ⟨rfl,rfl,hb,w.known_children P u b hb hi⟩
  case encode => exact hm
  case trial key m r c =>
    obtain ⟨j,hk',hp',hr,ha,hact⟩ := hm
    have hmem : m ∈ (book w.H P u).val := by
      by_contra hne
      exact hs ⟨hp',hne,hr⟩
    let b := book w.H P u
    have hslot : assignment w.H P u (Book.slot b m) = some m := by
      have he := Book.slot_spec b m
      rw [Book.add,dite_eq_left hmem] at he
      exact he
    have he := assignment_unique w.H P' u _ _ _ ha (assignment_mono _ _ h hslot)
    exact ⟨j,hk',hp',hr,he.symm ▸ hslot,hact⟩

def swapped := Assign.oracle w.seeds (assignment w.H P) w.K w.H

theorem reply_eq [Nonempty (WotsWord p)] {P' : Past p n} (h : P <+: P')
    (hd : Distinct w.seeds w.K) {q : Input p} (hg : w.NoGuess P q) :
    w.reply P q = w.swapped P' q := by
  have sep := Assign.separated hd (assignment_unique w.H P')
  unfold reply
  split
  · rename_i hc
    exact (Assign.assigned hc.choose.1 sep w.H (w.candidate_place P h hc.choose_spec)).symm
  · rename_i hn
    symm
    apply Program.unassigned
    rintro ⟨k,hk⟩
    exact hn ⟨k,w.place_candidate P h hg hk⟩

end World
end Graft
end
end
