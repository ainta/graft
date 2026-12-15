module
public import Graft.Tape

@[expose] public section

/-!
# Every randomized byte-level adversary is a mixture of typed strategies

The mixture does not depend on the hidden seeds or hash table. A call
at a noncanonical input can populate the lazy cache. Repeating it uses
that entry, and never a fresh independent sample in its place.
-/

noncomputable section
namespace Graft.Rpm

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.MultiUser
open leanSphincs.Transfer leanSphincs.MultiUser.Cover
open scoped Classical

variable {p : Profile} [Layout p] {n q s : ℕ} {X : Type}

def projection : (d : D) → Rng → SWorld.Range (.inr d)
  | .inl _ => Prod.fst
  | .inr _ => Prod.snd

theorem step_hash (S : Seeds n) (H : Table p) (d : D) :
    step S H (.inl (.inr d)) =
      (fun y => (projection d y,[])) <$> read H d := by
  rw [step_public]
  cases d with
  | inl x => rw [interpret_digest,Functor.map_map]; rfl
  | inr x => rw [interpret_xof,Functor.map_map]; rfl

theorem tape_hash (d : D)
    (k : SWorld.Range (.inr d) → Attack p n X) (c : Store) (hq : 1 ≤ q)
    (rest : ∀ y c, Nonempty (Tape (k y) c (q-1) s)) :
    Nonempty (Tape (query (.inl (.inr d)) k) c q s) := by
  by_cases h : canonical p d
  · obtain ⟨x,hx⟩ := h
    let : Fintype (SWorld.Range (.inr d)) := by
      cases d
      · exact inferInstanceAs (Fintype Dgst)
      · exact inferInstanceAs (Fintype Expansion.Xof)
    refine tape_mapped _ _ _ (.inl x) (projection d) hq (Nat.zero_le _)
      (fun S H P => ?_) (fun y => rest y c)
    have he : read H d = pure (H x) := hx ▸ read_wire H x
    rw [step_hash,he,map_pure]
    rfl
  · cases hc : c d with
    | none =>
      refine tape_private _ _ _ (projection d) (fun y => c.cacheQuery d y)
        (fun S H F => ?_) (fun y => ?_)
      · rw [step_hash,read_extra H d h,StateT.run_map,Eager.hashStep_run,hc]
        simp only [expectedValue_map,expectedValue_uniformSample]
      · obtain ⟨B⟩ := rest (projection d y) (c.cacheQuery d y)
        exact ⟨{ B with direct := fun i => (B.direct i).mono (Nat.sub_le _ _) }⟩
    | some y =>
      refine tape_private _ _ _ (fun _ : Unit => projection d y) (fun _ => c)
        (fun S H F => ?_) (fun _ => ?_)
      · rw [step_hash,read_extra H d h,StateT.run_map,Eager.hashStep_run,hc]
        simp only [expectedValue_map,expectedValue_pure,average_const]
      · obtain ⟨B⟩ := rest (projection d y) c
        exact ⟨{ B with direct := fun i => (B.direct i).mono (Nat.sub_le _ _) }⟩

theorem resolve (a : Attack p n X) (c : Store)
    (hq : QueryCostAtMost a advHashCalls q) (hs : QueryCostAtMost a requestCalls s) :
    Nonempty (Tape a c q s) := by
  induction a using OracleComp.inductionOn generalizing q s c with
  | pure x => exact tape_pure x c
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at hq hs
    rcases t with (i|d)|req
    · refine tape_private _ _ _ (fun u : Fin (i+1) => u) (fun _ => c)
        (fun S H F => ?_) (fun u => ih u c (hq.2 u) (hs.2 u))
      rw [step_public,interpret_coin,StateT.run_map,Eager.sampleStep_run,
        expectedValue_map,expectedValue_map]
      exact expectedValue_uniformSample (fun u : Fin (i+1) => F ((u,[]),c))
    · exact tape_hash d k c hq.1 (fun y c' => ih y c' (hq.2 y) (hs.2 y))
    · let : Fintype ((AWorld p n).Range (.inr req)) := inferInstanceAs (Fintype (Resp p))
      refine tape_mapped _ _ _ (.inr req) id hq.1 hs.1
        (fun S H P => ?_) (fun y => ih y c (hq.2 y) (hs.2 y))
      rw [step_sign]
      rfl

end Graft.Rpm
end
end
