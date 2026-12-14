module
public import Graft.Eager

@[expose] public section

/-!
# The adaptive oracle program after eager sampling

For fixed seeds and a fixed GRAFT table, only the attacker's private
coins and queries outside the canonical image still use randomness.
The writer keeps the full sequence of signing requests and outcomes.
-/

noncomputable section
namespace Graft.Rpm

open OracleComp OracleSpec ENNReal leanSphincs.MultiUser leanSphincs.Transfer
open leanSphincs.MultiUser.Cover
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ} {X : Type}

theorem interpret_sample (H : Table p) (a : ProbComp X) (c : Store) :
    (interpret H (liftM a)).run c = (·,c) <$> a := by
  change (interpret H (OracleComp.liftComp a _)).run c = _
  induction a using OracleComp.inductionOn generalizing c with
  | pure x =>
    rw [OracleComp.liftComp_pure,interpret_pure,StateT.run_pure,map_pure]
  | query_bind i k ih =>
    rw [OracleComp.liftComp_bind,OracleComp.liftComp_query]
    simp only [OracleQuery.cont_query,OracleQuery.input_query,id_map]
    change (interpret H (liftM (SWorld.query (.inl i)) >>= fun u =>
      OracleComp.liftComp (k u) _)).run c = _
    rw [interpret_bind,interpret_coin,StateT.run_bind,Eager.sampleStep_run]
    simp only [bind_map_left,ih,map_bind]

theorem sample_seeds :
    ∀ (n : ℕ) (G : Seeds n → ℝ≥0∞),
      expectedValue (Fin.mOfFn n fun _ => $ᵗ Seed) G = average G
  | 0, G => by
    have h : G = fun _ => G Fin.elim0 := funext fun g => congrArg G (funext fun i => i.elim0)
    rw [Fin.mOfFn_zero, expectedValue_pure,h,average_const]
  | n+1, G => by
    have h : average G = average fun a : Seed =>
        average fun g : Seeds n => G (Fin.cons a g) := by
      rw [← average_equiv (Fin.consEquiv fun _ => Seed) G,average_prod]
      rfl
    rw [Fin.mOfFn_succ,expectedValue_bind,h,expectedValue_uniformSample]
    refine congrArg average (funext fun a => ?_)
    rw [expectedValue_bind,← sample_seeds n]
    exact congrArg (expectedValue _) (funext fun rest => expectedValue_pure _ _)

variable (S : Seeds n) (H : Table p)

def pks : Public p n := fun u => (Game.keys S H u).1
def sks : UserKeys p n := fun u => (Game.keys S H u).2

theorem interpret_keygen (r : ℕ) :
    interpret H (simulateQ (hashW reader.cut) ((users p n r).keygen S)) =
      pure (pks S H,sks S H) := by
  change interpret H (simulateQ _ (splitKeys <$> Fin.mOfFn n
    (fun u => compile (keygen p (S u))))) = _
  rw [simulateQ_map,simulateQ_mOfFn,interpret_map]
  have he : interpret H (Fin.mOfFn n fun u => honest (keygen p (S u))) =
      pure (Game.keys S H) := by
    unfold interpret
    rw [simulateQ_mOfFn,simulateQ_mOfFn]
    change (Fin.mOfFn n fun u => interpret H (honest (keygen p (S u)))) = _
    simp only [interpret_honest]
    exact Fin.mOfFn_pure _ _
  unfold honest at he
  rw [he,map_pure]
  rfl

abbrev Attack (p : Profile) (n : ℕ) (X : Type) := OracleComp (AWorld p n) X

def writer : QueryImpl (AWorld p n) (WriterT (Logs p n) (OracleComp SWorld)) :=
  QueryImpl.ofLift SWorld (WriterT (Logs p n) (OracleComp SWorld)) + signingOracle reader.cut (users p n 0) (sks S H)

def step (t : (AWorld p n).Domain) := interpret H ((writer S H t).run)

def run (a : Attack p n X) := interpret H ((simulateQ (writer S H) a).run)

def value (a : Attack p n X) (c : Store) (V : X → Logs p n → ℝ≥0∞) :=
  expectedValue ((run S H a).run c) (fun z => V z.1.1 z.1.2)

theorem value_pure (x : X) (c : Store) (V : X → Logs p n → ℝ≥0∞) :
    value S H (pure x) c V = V x [] := by
  simp only [value,run,simulateQ_pure,WriterT.run_pure,interpret_pure,StateT.run_pure,
    expectedValue_pure]
  rfl

theorem value_query (t : (AWorld p n).Domain) (k : (AWorld p n).Range t → Attack p n X)
    (c : Store) (V : X → Logs p n → ℝ≥0∞) :
    value S H (liftM ((AWorld p n).query t) >>= k) c V =
      expectedValue ((step S H t).run c) fun z =>
        value S H (k z.1.1) z.2 (fun x l => V x (z.1.2 ++ l)) := by
  simp only [value,run,step,simulateQ_bind,simulateQ_spec_query,WriterT.run_bind',
    interpret_bind,interpret_map,StateT.run_bind,StateT.run_map,
    expectedValue_bind,expectedValue_map]
  rfl

theorem step_public (t : SWorld.Domain) :
    step S H (.inl t) =
      (fun y => (y,[])) <$> interpret H (liftM (SWorld.query t)) := by
  rw [← interpret_map]
  rfl

def signed (req : Req p n) := eval H (Graft.sign (sks S H req.1) req.2)

theorem step_sign (req : Req p n) :
    step S H (.inr req) = pure (signed S H req,[⟨req,signed S H req⟩]) := by
  have he : (writer S H (.inr req)).run = (fun y => (y,[⟨req,y⟩])) <$>
      honest (Graft.sign (sks S H req.1) req.2) := by
    simp [writer,signingOracle]
    rfl
  rw [step,he,interpret_map,interpret_honest,map_pure]
  rfl

end Graft.Rpm
end
end
