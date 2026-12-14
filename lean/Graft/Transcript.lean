module
public import Graft.Run

@[expose] public section

/-!
# Correspondence of the two signing transcripts

Reconstruct the request/response log from the moves of a deterministic
script. This keeps `none` and repeats. In particular the freshness
predicate tests the exact pair of message and signature.
-/

noncomputable section
namespace Graft.Rpm

open OracleComp OracleSpec ENNReal leanSphincs.MultiUser leanSphincs.Transfer
open leanSphincs.MultiUser.Cover
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ} {X : Type}

variable (S : Seeds n) (H : Table p)

def record : Move p n → Option ((_q : Req p n) × Resp p)
  | .inl _ => none
  | .inr req => some ⟨req,signed S H req⟩

def log (P : Past p n) : Logs p n := P.filterMap (record S H)

theorem log_append (P P' : Past p n) :
    log S H (P ++ P') = log S H P ++ log S H P' := List.filterMap_append

theorem log_length (P : Past p n) (u : Fin n) :
    (userLog (log S H P) u).length = requests P u := by
  rw [userLog_length]
  induction P with
  | nil => rfl
  | cons x xs ih =>
    rcases x with q|⟨v,m⟩
    · simp [log,record,requests,Move.forUser] at ih ⊢
      exact ih
    · by_cases h : u = v
      · subst v; simp [log,record,requests,Move.forUser,ih] at ih ⊢
      · simp [log,record,requests,Move.forUser,h,Ne.symm h] at ih ⊢
        exact ih

theorem log_member (P : Past p n) (u : Fin n) (m : Tx p) (σ : Signature p) :
    (∃ e ∈ userLog (log S H P) u, e.1 = m ∧ e.2 = some σ) ↔
      .inr (u,m) ∈ P ∧ signed S H (u,m) = some σ := by
  rw [exists_userLog_iff]
  constructor
  · rintro ⟨e,he,hreq,hresp⟩
    obtain ⟨x,hx,hx'⟩ := List.mem_filterMap.mp he
    rcases x with q|req
    · cases hx'
    · have he' : (⟨req,signed S H req⟩ : (_q : Req p n) × Resp p) = e :=
        Option.some.inj hx'
      subst e
      change req = _ at hreq
      subst req
      exact ⟨hx,hresp⟩
  · rintro ⟨hx,hresp⟩
    exact ⟨⟨(u,m),signed S H (u,m)⟩,List.mem_filterMap.mpr ⟨.inr (u,m),hx,rfl⟩,rfl,hresp⟩

def utility (r : ℕ) (f : Claim p n) (l : Logs p n) :=
  mark ((usersWinning r l f &&
    eval H (Graft.verify (pks S H f.1) f.2.1 f.2.2)) = true)

def output (a : Script p n X) (P : Past p n) (V : X → Logs p n → ℝ≥0∞) :=
  let z := play (Game.real S H) a P
  V z.1 (log S H z.2)

theorem output_utility (a : Strategy p n) (r : ℕ) :
    output S H (a (pks S H)) [] (utility S H r) =
      mark (Game.wins a r S H) := by
  refine congrArg mark ?_
  apply propext
  rw [Game.wins_phase]
  change (usersWinning r (log S H (Game.phase a S H).2) (Game.phase a S H).1 &&
    eval H (Graft.verify (pks S H (Game.phase a S H).1.1)
      (Game.phase a S H).1.2.1 (Game.phase a S H).1.2.2)) = true ↔ _
  rw [Bool.and_eq_true,usersWinning,decide_eq_true_eq,log_length,log_member,
    not_and,and_comm]
  rfl

theorem experiment (r : ℕ) (main : Main p n) :
    Pr{let z ← romExperiment reader.cut (users p n r) main}[z.1 = true] =
      average fun H : Table p => average fun S : Seeds n =>
        value S H (main (pks S H)) ∅ (utility S H r) := by
  rw [unified,eager _ p]
  refine congrArg average (funext fun H => ?_)
  unfold romGame
  rw [interpret_bind,StateT.run_bind,expectedValue_bind,interpret_sample,expectedValue_map]
  have hs : (users p n r).sample = Fin.mOfFn n fun _ => $ᵗ Seed := rfl
  rw [hs,sample_seeds]
  refine congrArg average (funext fun S => ?_)
  rw [interpret_bind,interpret_keygen,pure_bind,interpret_bind,StateT.run_bind,expectedValue_bind]
  unfold value
  refine congrArg (expectedValue _) (funext fun z => ?_)
  change expectedValue ((interpret H (honest (Graft.verify (pks S H z.1.1.1)
      z.1.1.2.1 z.1.1.2.2) >>= fun ok => pure (usersWinning r z.1.2 z.1.1 && ok))).run z.2)
      (fun y => mark (y.1 = true)) = _
  rw [interpret_bind,interpret_honest,pure_bind,interpret_pure,StateT.run_pure,expectedValue_pure]
  rfl

end Graft.Rpm
end
end
