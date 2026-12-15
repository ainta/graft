module
public import Graft.FastSign
public import Graft.VerifierPermutations
public import Graft.CorrectTyped
public import Graft.WireSecurity
@[expose] public section
/-!
# The cached signature scheme over a uniform permutation

The retained rows are part of the secret key type solely for convenience.
They consist of public Merkle hashes. They do not change between requests.
-/
noncomputable section
namespace Graft.Fast
open leanSphincs.Model leanSphincs.Transfer leanSphincs.Signing leanSphincs.MultiUser
open OracleComp OracleSpec ENNReal
open scoped Classical

def typed (p : Profile) [Layout p] :
    SignatureScheme Seed (PublicKey p) (Secret p) (Tx p) (Signature p) where
  sampleSeed := (Rpm.scheme p).sampleSeed
  generateKeys s := Rpm.overPi (generate p s)
  sign sk m := Rpm.overPi (sign sk m)
  verify := (Rpm.scheme p).verify

def scheme (p : Profile) [Layout p] (e : p.eth) :
    SignatureScheme Wire.SeedBytes Bytes (Secret p) Wire.Message Bytes :=
  Wire.encode (typed p) Bytes.digest (Wire.message e) (Wire.key p) (Wire.signature p)

variable {p : Profile} [Layout p] {X : Type}

theorem counted (π : Rpm.Pi) (a : Algo p X) :
    simulateQ (permutationImpl π) (withQueryCost permutationCallCost (Rpm.overPi a)) =
      pure (eval (Rpm.fixedTable π p) a, charge (Rpm.fixedTable π p) a) :=
  Rpm.lift_algo π a

theorem equal_correctness (π : Rpm.Pi) (a : OracleComp RandomPermutationOracles (Seed × Tx p)) :
    simulateQ (permutationImpl π) (correctnessGame (typed p) a) =
    simulateQ (permutationImpl π) (correctnessGame (Rpm.scheme p) a) := by
  rw [correctnessGame,correctnessGame,simulateQ_bind,simulateQ_bind]
  refine bind_congr ?_
  rintro ⟨s,m⟩
  obtain ⟨hk,hs⟩ := agrees (Rpm.fixedTable π p) s m
  simp only [typed,Rpm.scheme,simulateQ_bind,Rpm.fixed_eval,pure_bind,hk,hs]

theorem correct_typed (h : Graft.Correct.Bounds p) :
    leanSphincs.Model.Correct (typed p) Graft.Correct.failure := by
  intro q hq a ha
  refine le_trans (prEvent_runWithRandomPermutation_le _ _ _ _ ?_)
    (Graft.Correct.unrestricted h hq a)
  intro π
  rw [equal_correctness]

theorem correctness (e : p.eth) (h : Graft.Correct.Bounds p) :
    leanSphincs.Model.Correct (scheme p e) Graft.Correct.failure :=
  Wire.correct _ _ _ _ _ (correct_typed h)

variable [ShortInputs p]

theorem fixed : CostsAtMost (scheme p ShortInputs.eth) p.keyPerms p.permutations := by
  constructor
  · intro seed
    refine leanSphincs.Spec.prEvent_runWithRandomPermutation_eq_zero _ _ fun π => ?_
    simp only [scheme,Wire.encode,typed,withQueryCost_map,simulateQ_map,counted,map_pure,
      generate_charge]
    simp
  · intro k m σ
    have h := Wire.verified_cost (p:=p) k m σ
    refine le_antisymm ((prEvent_mono _ _ _ ?_).trans h.le) bot_le
    exact fun _ h => Or.inl h

end Graft.Fast
end
end

