module
public import Model.SufCma
@[expose] public section

/- The next two definitions are verbatim from ethereum/lean-sphincs
27c690a43fef4df2077002ab50bbbd0fd5c79f49, formal/Model/SufCma.lean.
The experiment and QueryKind definitions are unchanged. The final theorem
translates from the earlier singleton bound to the present signature. -/
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace leanSphincs.Model.Dec14
variable {Seed PublicKey SecretKey Message Signature : Type}

noncomputable def advantage [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxSignings : ℕ) (countingMode : Finset QueryKind) (q : ℕ)
    (adversary : Adversary numUsers PublicKey Message Signature) : ℝ≥0∞ :=
  Pr{let result ← runWithRandomPermutation (forgeryGame scheme adversary)}[
    result.won = true ∧ result.counts.work countingMode ≤ q ∧
      result.counts .signTarget ≤ maxSignings]

/-- `securityBits` bits of SUF-CMA security for up to `maxUsers` users, up to `maxSignings`
signatures of the user of the forgery, in the counting mode `countingMode`: for every number of
users from 1 to `maxUsers`, every adversary and every `q ≥ 1`, the probability that the adversary
wins with work at most `q` in `countingMode` and with at most `maxSignings` signing requests for the
user of the forgery is at most `q · 2^-securityBits`. `maxSignings` does not limit the signing
requests for the other users. Work of a kind outside `countingMode` is not charged to `q`. With
`maxUsers = 0` there is no number of users to bound, and every scheme satisfies the definition. -/
def StronglyUnforgeable [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxUsers : ℕ) (maxSignings : ℕ) (countingMode : Finset QueryKind)
    (securityBits : ℕ) : Prop :=
  ∀ numUsers : ℕ, 1 ≤ numUsers → numUsers ≤ maxUsers →
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : Adversary numUsers PublicKey Message Signature,
    advantage scheme maxSignings countingMode q adversary ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

theorem of_singleton [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (u l : ℕ) (mode : Finset QueryKind) (b : ℕ)
    (h : leanSphincs.Model.StronglyUnforgeable scheme u [({.signTarget},l)] mode b) :
    StronglyUnforgeable scheme u l mode b := by
  intro n hl hu q hq a
  simpa only [advantage,leanSphincs.Model.advantage,List.mem_singleton,forall_eq,
    QueryCounts.work,Finset.sum_singleton] using h n hl hu q hq a

end leanSphincs.Model.Dec14
end
