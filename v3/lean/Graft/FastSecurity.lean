module
public import Graft.FastRun
public import Graft.Security
public import Graft.CurrentModel
@[expose] public section
/-!
# Security of the cached implementation

Apply the transcript coupling to the SUF-CMA experiment with the
single-user or multi-user counting mode. Verification is identical on
the two sides, including its exact permutation cost.
-/
noncomputable section
namespace Graft.Fast
open leanSphincs.Model leanSphincs.Transfer leanSphincs.Signing leanSphincs.MultiUser
open OracleComp OracleSpec ENNReal
open scoped Classical
variable {p : Profile} [Layout p] {n : ℕ} (π : Rpm.Pi)
variable (seeds : Fin n → Seed)
variable (B : QueryCounts → Prop) (hB : ∀ c d, same c d → B c → B d)

theorem cached_draw (p : Profile) [Layout p] (n : ℕ) :
    simulateQ (permutationImpl π) (Fin.mOfFn n fun _ => userKeys (typed p)) =
      (fun ss => cachedKeys π ss p) <$> Fin.mOfFn n fun _ => (Rpm.scheme p).sampleSeed := by
  rw [simulateQ_mOfFn]
  let f := fun seed => (eval (Rpm.fixedTable π p) (generate p seed),
      charge (Rpm.fixedTable π p) (generate p seed))
  have h (seed : Seed) : simulateQ (permutationImpl π)
      (withQueryCost permutationCallCost ((typed p).generateKeys seed)) = pure (f seed) :=
    counted π _
  change _ = (fun (ss : Fin n → Seed) (u : Fin n) => f (ss u)) <$> Fin.mOfFn n (fun _ => (Rpm.scheme p).sampleSeed)
  rw [← mOfFn_map]
  congr 1
  funext _
  rw [userKeys,simulateQ_bind,simulateQ_permutationImpl_liftM]
  simp only [h,bind_pure_comp]
  rfl

theorem eager_draw (p : Profile) [Layout p] (n : ℕ) :
    simulateQ (permutationImpl π) (Fin.mOfFn n fun _ => userKeys (Rpm.scheme p)) =
      (fun ss => eagerKeys π ss p) <$> Fin.mOfFn n fun _ => (Rpm.scheme p).sampleSeed := by
  rw [simulateQ_mOfFn]
  let f := fun seed => (eval (Rpm.fixedTable π p) (keygen p seed),
      charge (Rpm.fixedTable π p) (keygen p seed))
  have h (seed : Seed) : simulateQ (permutationImpl π)
      (withQueryCost permutationCallCost ((Rpm.scheme p).generateKeys seed)) = pure (f seed) :=
    counted π _
  change _ = (fun (ss : Fin n → Seed) (u : Fin n) => f (ss u)) <$> Fin.mOfFn n (fun _ => (Rpm.scheme p).sampleSeed)
  rw [← mOfFn_map]
  congr 1
  funext _
  rw [userKeys,simulateQ_bind,simulateQ_permutationImpl_liftM]
  simp only [h,bind_pure_comp]

theorem key_eq (p : Profile) [Layout p] (u : Fin n) :
    (cachedKeys π seeds p u).1.1 = (eagerKeys π seeds p u).1.1 := by
  exact congrArg Prod.fst (generates_same (p:=p) (Rpm.fixedTable π p) (seeds u))

include hB in
theorem final_step (z : Fin n × Tx p × Signature p) (l : History p n)
    (c d : QueryCounts) (hc : same c d) :
    Pr{let v ← simulateQ (permutationImpl π)
        (usersTail (typed p) (cachedKeys π seeds p) (z,l,c))}[Wire.wins B v] ≤
    Pr{let v ← simulateQ (permutationImpl π)
        (usersTail (Rpm.scheme p) (eagerKeys π seeds p) (z,l,d))}[Wire.wins B v] := by
  simp only [usersTail,simulateQ_bind,key_eq]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ ?_
  intro y
  simp only [simulateQ_pure]
  refine prEvent_pure_le ?_
  rintro ⟨hw,hb⟩
  exact ⟨hw,hB _ _ (((hc.hidden _ (Or.inl rfl) _ _).plus _).plus _) hb⟩

include hB in
theorem game_le (a : Rpm.PiMain p n) :
    Pr{let z ← simulateQ (permutationImpl π) (usersGame (typed p) a)}[Wire.wins B z] ≤
    Pr{let z ← simulateQ (permutationImpl π) (usersGame (Rpm.scheme p) a)}[Wire.wins B z] := by
  rw [usersGame,usersGame,simulateQ_bind,simulateQ_bind,cached_draw,eager_draw,
    bind_map_left,bind_map_left]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ ?_
  intro ss
  simp only [key_eq]
  exact phase π ss (Wire.wins B) _ _ (final_step π ss B hB) _ [] 0 0 (fun _ _ _ => rfl)

theorem advantage_le {mode : Finset QueryKind} (hm : publicMode mode)
    (r q : ℕ) (a : Rpm.PiMain p n) :
    advantage (typed p) (Rpm.quota r) mode q a ≤
    advantage (Rpm.scheme p) (Rpm.quota r) mode q a := by
  unfold advantage
  refine prEvent_runWithRandomPermutation_le _ _ _ _ ?_
  intro π
  rw [forgeryGame_eq_users,forgeryGame_eq_users,simulateQ_map,simulateQ_map,prEvent_map,prEvent_map]
  refine game_le π (fun C => C.work mode ≤ q ∧ ∀ b ∈ Rpm.quota r, C.work b.1 ≤ b.2) ?_ a
  rintro c d he ⟨hw,hl⟩
  refine ⟨(he.work hm) ▸ hw,?_⟩
  intro b hb
  have heq : b = ({QueryKind.signTarget},r) := List.mem_singleton.mp hb
  subst b
  exact (he.work (mode:={.signTarget}) (by simp [publicMode])) ▸ (hl _ List.mem_cons_self)

theorem typed_security {mode : Finset QueryKind} (hm : publicMode mode)
    {users r bits : ℕ} (h : StronglyUnforgeable (Rpm.scheme p) users (Rpm.quota r) mode bits) :
    StronglyUnforgeable (typed p) users (Rpm.quota r) mode bits := by
  intro n hn hu q hq a
  exact (advantage_le hm r q a).trans (h n hn hu q hq a)

theorem security (eth : p.eth) {mode : Finset QueryKind} (hm : publicMode mode)
    {users r bits : ℕ} (h : StronglyUnforgeable (Rpm.scheme p) users (Rpm.quota r) mode bits) :
    StronglyUnforgeable (scheme p eth) users (Rpm.quota r) mode bits :=
  Wire.encoded_security _ _ _ _ _ (Wire.zero p) (typed_security hm h)

theorem current (eth : p.eth) {mode : Finset QueryKind} (hm : publicMode mode)
    {users r bits : ℕ} (h : StronglyUnforgeable (Rpm.scheme p) users (Rpm.quota r) mode bits) :
    Dec14.StronglyUnforgeable (scheme p eth) users r mode bits :=
  Dec14.of_singleton _ _ _ _ _ (security eth hm h)

end Graft.Fast
end
end

