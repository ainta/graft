module
public import Graft.Focus
public import Graft.Multiplicity

@[expose] public section

/-!
# Bounds on hidden-input guesses

Number only public queries, including the verifier. At each such query
there is at most one seed and one salt to guess for each user. For an
addressed hash choose one hidden predecessor, if any. The position is
selected without using its label and the prefix multiplicity is retained
when the per-user bounds are summed.
-/

noncomputable section
namespace Graft
open Vault Pos leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ}

def Input.subjectField : Input p → Subject p
  | .trial _ m _ _ => m
  | _ => 0

def Input.saltField : Input p → Salt
  | .trial _ _ s _ => s
  | _ => 0

namespace Focus

variable (a : Strategy p n) (i : ℕ) (u : Fin n) (w : World p n)

def seedTest := live a i w ∧ w.keyGuess u (step a i w).query

theorem seed_test :
    prob (seedTest a i u) ≤ unitRate 256 := by
  have h := prob_fixed (live a i)
    (fun v => v.seeds u = (step a i v).query.keySeed.getD 0) (World.seedCell u)
    (fun v hl s => (stable a i v hl (Related.seed v _ u s)).1)
    (unitRate 256) (by
      intro v hl
      apply le_trans _ (avg_point ((step a i v).query.keySeed.getD 0)).le
      apply average_mono
      intro s
      rw [(stable a i v hl (Related.seed v _ u s)).2,World.seed_read])
  apply le_trans _ (h.trans (by
    apply le_trans (mul_le_mul' (show prob (live a i) ≤ 1 from average_le_of_le
      (fun _ => mark_le_one _)) le_rfl)
    rw [one_mul]))
  apply prob_mono
  rintro v ⟨hl,hg⟩
  refine ⟨hl,?_⟩
  unfold World.keyGuess at hg
  rw [hg]; rfl

def unsigned :=
  live a i w ∧ (step a i w).query.subjectField ∉ (book w.H (step a i w).past u).val

def saltTest := live a i w ∧ w.saltGuess (step a i w).past u (step a i w).query

def saltPick := World.saltCell (p := p) (n := n) u (step a i w).query.subjectField

theorem salt_stable (h : unsigned a i u w) (s : Salt) :
    let w' := (saltPick a i u w).set w s
    live a i w' ∧ step a i w' = step a i w :=
  stable a i w h.1 (Related.unsigned w _ u _ h.2 s)

theorem salt_test :
    prob (saltTest a i u) ≤ unitRate 192 := by
  let eligible := unsigned a i u
  let hit := fun v : World p n =>
    saltFor v.K u (step a i v).query.subjectField = (step a i v).query.saltField
  have h := prob_charge eligible hit (saltPick a i u) (by
      intro v hv s
      obtain ⟨hl,he⟩ := salt_stable a i u v hv s
      refine ⟨⟨hl,?_⟩,?_⟩
      · rw [he]; exact hv.2
      · unfold saltPick
        exact congrArg (fun t : Turn p n => World.saltCell u t.query.subjectField) he)
    (unitRate 192) (by
      intro v hv
      apply le_trans _ (avg_point (step a i v).query.saltField).le
      apply average_mono
      intro s
      unfold hit
      rw [(salt_stable a i u v hv s).2,saltPick,World.salt_read])
  have hone : prob eligible ≤ 1 := average_le_of_le (fun _ => mark_le_one _)
  apply le_trans _ (h.trans ((mul_le_mul' hone le_rfl).trans_eq (one_mul _)))
  apply prob_mono
  rintro v ⟨hl,hg⟩
  unfold eligible unsigned hit
  generalize hq : (step a i v).query = q at hg ⊢
  cases q <;> simp only [World.saltGuess] at hg
  exact ⟨⟨hl,hg.2.1⟩,hg.2.2⟩

def wanted (w : World p n) (u : Fin n) (t : Turn p n) : Vertex p × Label p :=
  let default := (⟨root p,valid_root p⟩,0)
  match t.query with
  | .hash _ b =>
    if h : w.unseen t.past u b then (b.pred h.choose,b.2 h.choose) else default
  | _ => default

theorem wanted_eq {v : World p n} {t : Turn p n} (h : Related w v t.past) :
    wanted v u t = wanted w u t := by
  unfold wanted
  cases t.query <;> try rfl
  have he : v.visible t.past u = w.visible t.past u := funext fun _ => propext (h.visible _ _ _)
  unfold World.unseen
  rw [he]

def concealed :=
  let t := step a i w
  live a i w ∧ tag w.K u = t.query.tag ∧ ¬w.visible t.past u (wanted w u t).1.val

def guessed :=
  let x := wanted w u (step a i w)
  labels w.K u x.1.val = x.2

def inputTest := live a i w ∧ w.inputGuess (step a i w).past u (step a i w).query

theorem input_test_le (h : inputTest a i u w) : concealed a i u w ∧ guessed a i u w := by
  obtain ⟨hl,hg⟩ := h
  generalize hs : step a i w = t at hg
  unfold concealed guessed
  rw [hs]
  obtain ⟨P,q⟩ := t
  cases q <;> simp only [World.inputGuess] at hg
  obtain ⟨ht,hb,hy⟩ := hg
  simp only [wanted,dite_eq_left hb]
  exact ⟨⟨hl,ht,hb.choose_spec⟩,hy⟩

def inputPick := World.labelCell (n := n) u (wanted w u (step a i w)).1

theorem input_stable (h : concealed a i u w) (y : Label p) :
    let w' := (inputPick a i u w).set w y
    concealed a i u w' ∧ wanted w' u (step a i w') = wanted w u (step a i w) := by
  unfold inputPick
  have rel := Related.hidden w (step a i w).past u _ h.2.2 y
  obtain ⟨hl,he⟩ := stable a i w h.1 rel
  have hw := wanted_eq u w rel
  refine ⟨⟨hl,?_,?_⟩,?_⟩
  · rw [he,rel.tags]; exact h.2.1
  · rw [he,hw,rel.visible]; exact h.2.2
  · rw [he,hw]

theorem input_test :
    prob (inputTest a i u) ≤ prob (concealed a i u) * unitRate p.bits := by
  apply (prob_mono (input_test_le a i u)).trans
  apply prob_charge _ _ (inputPick a i u)
  · intro v hv y
    obtain ⟨he,hx⟩ := input_stable a i u v hv y
    refine ⟨he,?_⟩
    exact congrArg (fun z : Vertex p × Label p => World.labelCell u z.1) hx
  · intro v hv
    apply le_trans _ (avg_point (wanted v u (step a i v)).2).le
    apply average_mono
    intro y
    unfold guessed
    rw [(input_stable a i u v hv y).2]
    simp only [inputPick,World.label_read,le_rfl]

theorem input_all [Nonempty (Challenge p)] :
    prob (fun v => ∃ j, inputTest a i j v) ≤ prefixRate n * unitRate p.bits := by
  apply (prob_exists _).trans
  apply (Finset.sum_le_sum (fun j _ => input_test a i j)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul' (Setup.eligible_sum (concealed a i)
    (fun v => (step a i v).query.tag) (fun _ _ h => h.2.1)) le_rfl

end Focus
end Graft
end
end
