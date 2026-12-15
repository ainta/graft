module
public import Graft.Unified

@[expose] public section

/-!
# Eager evaluation of exactly the canonical GRAFT inputs

All byte strings are valid adversarial queries. We sample the table on
the finite image of `Input.wire` up front. The remaining answers continue
to use an independent lazy cache, including repeated queries.
-/

noncomputable section
namespace Graft.Rpm

open OracleComp OracleSpec ENNReal leanSphincs.MultiUser leanSphincs.Transfer
open leanSphincs.MultiUser.Cover
open scoped Classical

variable {p : Profile} [Layout p] {X Y : Type}

def canonical (p : Profile) [Layout p] : D → Prop :=
  fun d => d ∈ Set.range (Input.wire (p := p))

def wires (p : Profile) [Layout p] : Input p ≃ {d // canonical p d} :=
  Equiv.ofInjective (Input.wire (p := p)) Input.wire_injective

def wired (p : Profile) [Layout p] : Table p ≃ ({d // canonical p d} → Rng) :=
  Equiv.arrowCongr (wires p) (Equiv.refl _)

def interpret (H : Table p) (a : OracleComp SWorld X) : StateT Store ProbComp X :=
  simulateQ (Eager.eagerImpl (canonical p) (wired p H)) (simulateQ splitImpl a)

def read (H : Table p) (d : D) : StateT Store ProbComp Rng :=
  Eager.hashEager (canonical p) (wired p H) d

theorem read_wire (H : Table p) (q : Input p) :
    read H q.wire = pure (H q) := by
  have h : canonical p q.wire := ⟨q,rfl⟩
  rw [read,Eager.hashEager,dite_eq_left h]
  change (pure (H ((wires p).symm (wires p q))) : StateT Store ProbComp Rng) = _
  rw [Equiv.symm_apply_apply]

theorem read_extra (H : Table p) (d : D) (h : ¬canonical p d) :
    read H d = Eager.hashStep d := by
  rw [read,Eager.hashEager,dite_eq_right h]

theorem eager (a : OracleComp SWorld Bool) (p : Profile) [Layout p] :
    Pr{let b ← RandomOracleModel.run (simulateQ splitImpl a)}[b = true] =
      average fun H : Table p =>
        expectedValue ((interpret H a).run ∅) (fun z => mark (z.1 = true)) := by
  let : Fintype {d // canonical p d} := Fintype.ofEquiv _ (wires p)
  unfold RandomOracleModel.run
  rw [StateT.run'_eq,prEvent_map,← expectedValue_ite_one]
  have eq := Eager.expectedValue_run_eq_average_eager (canonical p)
    (fun b : Bool => mark (b = true)) (simulateQ splitImpl a)
  rw [← average_equiv (wired p)] at eq
  refine Eq.trans ?_ eq
  refine congrArg (expectedValue _) (funext fun z => ?_)
  by_cases h : z.1 = true <;> simp [h]

section

variable (H : Table p)

@[simp] theorem interpret_pure (x : X) :
    interpret H (pure x) = pure x := by
  simp only [interpret,simulateQ_pure]

theorem interpret_bind (a : OracleComp SWorld X) (f : X → OracleComp SWorld Y) :
    interpret H (a >>= f) = (interpret H a >>= fun x => interpret H (f x)) := by
  simp only [interpret,simulateQ_bind]

theorem interpret_map (a : OracleComp SWorld X) (f : X → Y) :
    interpret H (f <$> a) = f <$> interpret H a := by
  simp only [interpret,simulateQ_map]

theorem interpret_coin (i : ℕ) :
    interpret H (liftM (SWorld.query (.inl i))) = Eager.sampleStep i := by
  simp only [interpret,simulateQ_spec_query,splitImpl]
  rfl

theorem interpret_digest (x : Bytes) :
    interpret H (liftM (SWorld.query (.inr (.inl x)))) =
      Prod.fst <$> read H (.inl x) := by
  simp only [interpret,simulateQ_spec_query,splitImpl,simulateQ_map]
  rfl

theorem interpret_xof (x : Bytes) :
    interpret H (liftM (SWorld.query (.inr (.inr x)))) =
      Prod.snd <$> read H (.inr x) := by
  simp only [interpret,simulateQ_spec_query,splitImpl,simulateQ_map]
  rfl

def honest (a : Algo p X) := simulateQ (hashW reader.cut) (compile a)

theorem interpret_hash (q : Input p) :
    interpret H (simulateQ (hashW reader.cut) (hash q)) = pure (q.view (H q)) := by
  have h := read_wire H q
  cases hx : q.usesX <;>
    simp only [hash,Input.view,Input.wire,hx,Bool.false_eq_true,ite_false,ite_true,
      simulateQ_map,simulateQ_spec_query,hashW,interpret_map] at h ⊢
  · rw [interpret_digest,h,map_pure,map_pure]
  · rw [interpret_xof,h,map_pure,map_pure,map_pure]; rfl

theorem interpret_honest (a : Algo p X) :
    interpret H (honest a) = pure (eval H a) := by
  induction a using OracleComp.inductionOn with
  | pure => simp [honest,compile]
  | query_bind q k ih =>
    change interpret H (honest (ask q >>= k)) = pure (eval H (ask q >>= k))
    have h : honest (ask q >>= k) =
        (simulateQ (hashW reader.cut) (hash q) >>= fun y => honest (k y)) := by
      simp only [honest,compile,ask,simulateQ_bind,simulateQ_spec_query]
    rw [h,interpret_bind,interpret_hash,pure_bind,ih,eval_bind,eval_ask]

end
end Graft.Rpm
end
end
