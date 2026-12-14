module
public import Graft.Transcript

@[expose] public section

/-!
# Resolving the randomness of an adaptive program

A tape preselects a continuation for every possible reply. Sampling all
these continuations in advance preserves each selected marginal. The
representation works for every fixed table and seed vector, so the final
tape is independent of the hidden game data.
-/

noncomputable section
namespace Graft.Rpm

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.MultiUser
open leanSphincs.Transfer leanSphincs.MultiUser.Cover
open scoped Classical

variable {p : Profile} [Layout p] {n q s : ℕ} {X : Type}

structure Tape (a : Attack p n X) (c : Store) (q s : ℕ) where
  carrier : Type
  [finite : Fintype carrier]
  [populated : Nonempty carrier]
  pick : carrier → Script p n X
  direct : ∀ i, QueryCostAtMost (pick i) (Play.charge Move.direct) q
  signs : ∀ i, QueryCostAtMost (pick i) (Play.charge Move.sign) s
  same : ∀ (S : Seeds n) (H : Table p) (P : Past p n) (V : X → Logs p n → ℝ≥0∞),
    value S H a c (fun x l => V x (log S H P ++ l)) =
      average fun i => output S H (pick i) P V

attribute [instance] Tape.finite Tape.populated

theorem tape_pure (x : X) (c : Store) :
    Nonempty (Tape (p := p) (n := n) (pure x) c q s) := by
  refine ⟨{ carrier := Unit
            pick := fun _ => pure x
            direct := fun _ => isWeightBound_pure _ _ _
            signs := fun _ => isWeightBound_pure _ _ _
            same := ?_ }⟩
  intro S H P V
  simp only [value_pure,List.append_nil,average_const,output,Play.pure_run]

abbrev query (t : (AWorld p n).Domain) (k : (AWorld p n).Range t → Attack p n X) :=
  (liftM ((AWorld p n).query t) : Attack p n _) >>= k

variable (t : (AWorld p n).Domain) (k : (AWorld p n).Range t → Attack p n X) (c : Store)

/-- A request or a canonical byte-string call takes one typed step.
Only the public projection of its answer reaches the continuation. -/
theorem tape_mapped [Fintype ((AWorld p n).Range t)] (d : Move p n)
    (project : (Interface p n).Range d → (AWorld p n).Range t)
    (hd : Play.charge Move.direct d ≤ q)
    (hs : Play.charge Move.sign d ≤ s)
    (hstep : ∀ S H P, step S H t =
      pure (project (Game.real S H P d),log S H [d]))
    (rest : ∀ y, Nonempty (Tape (k y) c
      (q-Play.charge Move.direct d) (s-Play.charge Move.sign d))) :
    Nonempty (Tape (query t k) c q s) := by
  let B := fun y => Classical.choice (rest y)
  let R := fun y => (B y).carrier
  let pick := fun (i : ∀ y, R y) =>
    (liftM ((Interface p n).query d) : Script p n _) >>= fun u =>
      (B (project u)).pick (i (project u))
  refine ⟨{ carrier := (y : _) → R y
            pick := pick
            direct := ?_
            signs := ?_
            same := ?_ }⟩
  · intro i
    exact (isWeightBound_query_bind_iff _ _ _ _).mpr
      ⟨hd,fun u => (B (project u)).direct (i (project u))⟩
  · intro i
    exact (isWeightBound_query_bind_iff _ _ _ _).mpr
      ⟨hs,fun u => (B (project u)).signs (i (project u))⟩
  · intro S H P V
    rw [query,value_query,hstep S H P,StateT.run_pure,expectedValue_pure]
    simp only [← List.append_assoc,← log_append]
    let y := project (Game.real S H P d)
    rw [(B y).same]
    refine Eq.trans ((Cell.field R y).uniform
      (fun j => output S H ((B y).pick j) (P ++ [d]) V)).symm ?_
    refine congrArg average (funext fun i => ?_)
    unfold output pick
    rw [Play.query]
    rfl

/-- A private draw or an unrelated random-oracle query can be put on
the tape, including the cache state left by that answer. -/
theorem tape_private {I : Type} [Fintype I] [Nonempty I]
    (answer : I → (AWorld p n).Range t) (next : I → Store)
    (independent : ∀ S H (F : ((AWorld p n).Range t × Logs p n) × Store → ℝ≥0∞),
      expectedValue ((step S H t).run c) F =
        average fun i => F ((answer i,[]),next i))
    (rest : ∀ i, Nonempty (Tape (k (answer i)) (next i) q s)) :
    Nonempty (Tape (query t k) c q s) := by
  let B := fun i => Classical.choice (rest i)
  let R := fun i => (B i).carrier
  refine ⟨{ carrier := I × ((i : I) → R i)
            pick := fun z => (B z.1).pick (z.2 z.1)
            direct := fun z => (B z.1).direct _
            signs := fun z => (B z.1).signs _
            same := ?_ }⟩
  intro S H P V
  rw [query,value_query,independent,average_prod]
  refine congrArg average (funext fun i => ?_)
  simp only [List.nil_append]
  rw [(B i).same]
  exact ((Cell.field R i).uniform (fun j => output S H ((B i).pick j) P V)).symm

end Graft.Rpm
end
end
