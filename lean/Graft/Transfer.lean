module
public import Graft.Cost
public import Graft.RomSecurity
public import Proof.Transfer.OneUser

@[expose] public section

/-!
# GP3 under one shared uniform permutation

This is the upstream indifferentiability transfer with the GRAFT two
sponge scheme. It charges the calls of all parties in its quadratic
loss. The ROM bound charges only direct calls and the final verifier.
-/

noncomputable section
namespace Graft.Rpm

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer
open leanSphincs.Signing leanSphincs.MultiUser
open scoped Classical

variable {p : Profile} [Layout p] {n q s r : ℕ} {X : Type}

theorem fixed_eval (σ : Pi) (a : Algo p X) :
    simulateQ (permutationImpl σ) (overPi a) = pure (eval (fixedTable σ p) a) := by
  have h := lift_algo σ a
  unfold leanSphincs.Spec.LiftsC at h
  rw [← fst_map_withQueryCost permutationCallCost (overPi a),simulateQ_map,h,map_pure]
  rfl

/-- For a fixed permutation the key generation following a given seed
is deterministic. Thus we may draw all seeds at the start of the game. -/
theorem plain_eq (r : ℕ) (σ : Pi) (a : PiMain p n) :
    simulateQ (permutationImpl σ) (plainUsersGame (scheme p) n r a) =
      simulateQ (permutationImpl σ) (forgeryGameWithWin (usersWithWin (scheme p) n r) a) := by
  let key := fun seed => eval (fixedTable σ p) (keygen p seed)
  have hk (seed : Seed) : simulateQ (permutationImpl σ) ((scheme p).generateKeys seed) =
      pure (key seed) := fixed_eval σ _
  have he : (Fin.mOfFn n fun _ => simulateQ (permutationImpl σ)
      (liftM (scheme p).sampleSeed >>= (scheme p).generateKeys)) =
      (fun ss u => key (ss u)) <$> Fin.mOfFn n fun _ => (scheme p).sampleSeed := by
    rw [← mOfFn_map]
    congr 1
    funext _
    rw [simulateQ_bind,simulateQ_permutationImpl_liftM]
    simp only [hk,bind_pure_comp]
  rw [plainUsersGame,simulateQ_bind,simulateQ_mOfFn,he,bind_map_left]
  simp only [forgeryGameWithWin,usersWithWin,simulateQ_bind,simulateQ_map,
    simulateQ_permutationImpl_liftM,simulateQ_mOfFn,hk,Fin.mOfFn_pure,map_pure,
    pure_bind,splitKeys,plainUsersTail]

def loss (b : ℕ) : ℝ≥0∞ := (b : ℝ≥0∞)^2 / 2^509

def pathBound (p : Profile) (n r q s : ℕ) :=
  romBound p n r (q+p.verifyCalls) + loss (total p n q s)

theorem paths [Nonempty (Challenge p)] [Nonempty (WotsWord p)]
    (eth : p.eth) (hr : r ≤ 2^(8*p.msgBytes)) (a : PiMain p n)
    (hq : ∀ pk, QueryCostAtMost (a pk) ownCalls q)
    (hs : ∀ pk, QueryCostAtMost (a pk) signingRequests s) :
    Pr{let b ← runWithRandomPermutation
        (plainUsersGame (scheme p) n r a)}[b = true] ≤ pathBound p n r q s := by
  have h := (forgeryGame_le_rom Bytes.digest reader (users p n r) a _
    (game_cost r a hq hs)).1
  rw [← users_eq] at h
  refine le_trans (prEvent_runWithRandomPermutation_le _ _ _ _ ?_) (h.trans ?_)
  · intro σ
    rw [plain_eq]
  · apply add_le_add _ le_rfl
    exact rom_security eth hr _
      (fun pk => romAdvOf_advHashCalls Bytes.digest reader a q pk (hq pk))
      (fun pk => romAdvOf_requestCalls Bytes.digest reader a s pk (hs pk))

/-- Truncation retains all the winning paths for which the attacker has
at most `q` direct calls and at most `s` signing requests. -/
theorem cut_paths [Nonempty (Challenge p)] [Nonempty (WotsWord p)]
    (eth : p.eth) (hr : r ≤ 2^(8*p.msgBytes)) (a : PiMain p n)
    (q s : ℕ) :
    Pr{let z ← runWithRandomPermutation (forgeryGame (scheme p) a)}[
      z.won = true ∧ z.counts .direct ≤ q ∧ z.counts .sign ≤ s ∧
      z.counts .signTarget ≤ r] ≤ pathBound p n r q s := by
  refine le_trans (prEvent_runWithRandomPermutation_le _ _ _ _ ?_)
    (paths eth hr (fun pk => truncate (a pk) q s)
      (fun _ => truncate_permutationCost _ _ _)
      (fun _ => truncate_signingCost _ _ _))
  exact fun σ => prEvent_forgeryGame_le_plain (scheme p) a q s r σ

end Graft.Rpm
end
end
