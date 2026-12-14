module
public import Graft.Hashing
public import Proof.MultiUser.Infrastructure.Eager

@[expose] public section

/-!
# Unifying the lazy random oracles for GRAFT

The cache argument below is adapted from ethereum/lean-sphincs,
Proof/MultiUser/Unified/Bridge.lean at the commit in Upstream/COMMIT.
The original and both licenses are in Upstream/. Here the pair is
the GRAFT digest and a SHAKE prefix with GRAFT's maximum read length.
-/

noncomputable section
namespace Graft.Rpm

open OracleComp OracleSpec leanSphincs.MultiUser leanSphincs.Transfer
open RandomOracleModel

abbrev D := Bytes ⊕ Bytes
abbrev Rng := Expansion.Answer
abbrev UWorld := RandomOracleModel.World D Rng
abbrev Store := Eager.Cache D Rng
variable {α : Type}

/-- The queries of the two-oracle world answered with the unified oracle: samples as they are, a
Keccak-256 query by the first component of the answer at `.inl x`, a SHAKE256 query by the second
component of the answer at `.inr x`. -/
def splitImpl : QueryImpl SWorld (OracleComp UWorld)
  | .inl n => liftM (UWorld.query (.inl n))
  | .inr (.inl x) => Prod.fst <$> (liftM (UWorld.query (.inr (.inl x))) : OracleComp UWorld Rng)
  | .inr (.inr x) => Prod.snd <$> (liftM (UWorld.query (.inr (.inr x))) : OracleComp UWorld Rng)

/-- The cache of the two oracles is the projection of the cache of the unified oracle. -/
def CacheRel (c₁ : (RoSpec Dgst Expansion.Xof).QueryCache) (c : Eager.Cache D Rng) : Prop :=
  (∀ x, c₁ (.inl x) = (c (.inl x)).map Prod.fst) ∧ ∀ x, c₁ (.inr x) = (c (.inr x)).map Prod.snd

theorem cacheRel_empty : CacheRel ∅ ∅ :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem CacheRel.cacheQuery_inl {c₁ : (RoSpec Dgst Expansion.Xof).QueryCache}
    {c : Eager.Cache D Rng} (h : CacheRel c₁ c) (x : Bytes) (y : Rng) :
    CacheRel (c₁.cacheQuery (.inl x) y.1) (c.cacheQuery (.inl x) y) := by
  constructor
  · intro x'
    by_cases hx : x' = x
    · subst hx
      rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
      rfl
    · have hne : (Sum.inl x' : Bytes ⊕ Bytes) ≠ .inl x := fun h => hx (Sum.inl_injective h)
      rw [QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_of_ne _ _ hne]
      exact h.1 x'
  · intro x'
    have hne : (Sum.inr x' : Bytes ⊕ Bytes) ≠ .inl x := Sum.inr_ne_inl
    rw [QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_of_ne _ _ hne]
    exact h.2 x'

theorem CacheRel.cacheQuery_inr {c₁ : (RoSpec Dgst Expansion.Xof).QueryCache}
    {c : Eager.Cache D Rng} (h : CacheRel c₁ c) (x : Bytes) (y : Rng) :
    CacheRel (c₁.cacheQuery (.inr x) y.2) (c.cacheQuery (.inr x) y) := by
  constructor
  · intro x'
    have hne : (Sum.inl x' : Bytes ⊕ Bytes) ≠ .inr x := Sum.inl_ne_inr
    rw [QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_of_ne _ _ hne]
    exact h.1 x'
  · intro x'
    by_cases hx : x' = x
    · subst hx
      rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
      rfl
    · have hne : (Sum.inr x' : Bytes ⊕ Bytes) ≠ .inr x := fun h => hx (Sum.inr_injective h)
      rw [QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_of_ne _ _ hne]
      exact h.2 x'

/-- A uniform pair read in its first component is a uniform first component. -/
theorem uniform_fst_evalDistEq {γ : Type} (F : Dgst → ProbComp γ) :
    (($ᵗ Rng) >>= fun y => F y.1) =ᵈ (($ᵗ Dgst) >>= F) := by
  refine (uniform_pair_evalDistEq (Equiv.refl Rng) fun y => F y.1).symm.trans ?_
  exact EvalDistEq.bind_right _ fun a => EvalDistEq.bind_const ($ᵗ Expansion.Xof) (F a)

/-- A uniform pair read in its second component is a uniform second component. -/
theorem uniform_snd_evalDistEq {γ : Type} (F : Expansion.Xof → ProbComp γ) :
    (($ᵗ Rng) >>= fun y => F y.2) =ᵈ (($ᵗ Expansion.Xof) >>= F) := by
  refine (uniform_pair_evalDistEq (Equiv.refl Rng) fun y => F y.2).symm.trans ?_
  exact EvalDistEq.bind_const ($ᵗ Dgst) (($ᵗ Expansion.Xof) >>= F)

/-- **Two lazy oracles, one lazy oracle.** From caches in `CacheRel`, a computation of the
two-oracle world has the same output distribution under the two lazy oracles and, through
`splitImpl`, under the unified lazy oracle. -/
theorem run'_romImpl_evalDistEq (oa : OracleComp SWorld α) :
    ∀ {c₁ : (RoSpec Dgst Expansion.Xof).QueryCache} {c : Eager.Cache D Rng}, CacheRel c₁ c →
      (simulateQ (RoSpec Dgst Expansion.Xof).romImpl oa).run' c₁ =ᵈ
        (simulateQ (RandomOracleModel.impl D Rng) (simulateQ splitImpl oa)).run' c := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro c₁ c _; simp only [simulateQ_pure]; exact EvalDistEq.rfl
  | query_bind t k ih =>
    intro c₁ c h
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    rcases t with n | x | x
    · rw [roSim.run_apply_inl]
      change _ =ᵈ ((Eager.sampleStep n).run c >>= _)
      rw [Eager.sampleStep_run]
      simp only [bind_map_left]
      exact EvalDistEq.bind_right _ fun u => ih u h
    · rw [romImpl_inr_run]
      change _ =ᵈ ((Prod.fst <$> (D →ₒ Rng).romImpl (.inr (.inl x))).run c >>= _)
      rw [StateT.run_map, romImpl_inr_run]
      rcases hc : c (.inl x) with _ | y
      · have hc₁ : c₁ (.inl x) = none := by rw [h.1 x, hc]; rfl
        rw [roStep_of_none hc₁, roStep_of_none hc]
        simp only [bind_assoc, pure_bind, map_bind, map_pure]
        change (($ᵗ Dgst) >>= fun y => (fun z => z.1) <$>
            (simulateQ (RoSpec Dgst Expansion.Xof).romImpl (k y)).run
              (c₁.cacheQuery (.inl x) y)) =ᵈ
          (($ᵗ Rng) >>= fun y => (fun z => z.1) <$>
            (simulateQ (RandomOracleModel.impl D Rng) (simulateQ splitImpl (k y.1))).run (c.cacheQuery (.inl x) y))
        exact (uniform_fst_evalDistEq _).symm.trans
          (EvalDistEq.bind_right _ fun y => ih y.1 (h.cacheQuery_inl x y))
      · have hc₁ : c₁ (.inl x) = some y.1 := by rw [h.1 x, hc]; rfl
        rw [roStep_of_some hc₁, roStep_of_some hc]
        simp only [pure_bind, map_pure]
        exact ih y.1 h
    · rw [romImpl_inr_run]
      change _ =ᵈ ((Prod.snd <$> (D →ₒ Rng).romImpl (.inr (.inr x))).run c >>= _)
      rw [StateT.run_map, romImpl_inr_run]
      rcases hc : c (.inr x) with _ | y
      · have hc₁ : c₁ (.inr x) = none := by rw [h.2 x, hc]; rfl
        rw [roStep_of_none hc₁, roStep_of_none hc]
        simp only [bind_assoc, pure_bind, map_bind, map_pure]
        change (($ᵗ Expansion.Xof) >>= fun y => (fun z => z.1) <$>
            (simulateQ (RoSpec Dgst Expansion.Xof).romImpl (k y)).run
              (c₁.cacheQuery (.inr x) y)) =ᵈ
          (($ᵗ Rng) >>= fun y => (fun z => z.1) <$>
            (simulateQ (RandomOracleModel.impl D Rng) (simulateQ splitImpl (k y.2))).run (c.cacheQuery (.inr x) y))
        exact (uniform_snd_evalDistEq _).symm.trans
          (EvalDistEq.bind_right _ fun y => ih y.2 (h.cacheQuery_inr x y))
      · have hc₁ : c₁ (.inr x) = some y.2 := by rw [h.2 x, hc]; rfl
        rw [roStep_of_some hc₁, roStep_of_some hc]
        simp only [pure_bind, map_pure]
        exact ih y.2 h

/-- From empty caches. -/
theorem romImpl_evalDistEq_unified (oa : OracleComp SWorld α) :
    (simulateQ (RoSpec Dgst Expansion.Xof).romImpl oa).run' ∅ =ᵈ
      RandomOracleModel.run (simulateQ splitImpl oa) :=
  run'_romImpl_evalDistEq oa cacheRel_empty

variable {p : Profile} [Layout p] {n : ℕ}

theorem unified (r : ℕ) (main : Main p n) :
    Pr{let z ← romExperiment reader.cut (users p n r) main}[z.1 = true] =
      Pr{let b ← RandomOracleModel.run
          (simulateQ splitImpl (romGame reader.cut (users p n r) main))}[b = true] := by
  rw [prob_romExperiment]
  exact (romImpl_evalDistEq_unified _).prEvent_eq _

end Graft.Rpm
end
end
