module
public import Graft.BytesStrategy
public import Graft.TypedSecurity

@[expose] public section

/-!
# GP5 security with adaptive byte-string random oracles

The experiment here is the one used by the upstream permutation
transfer. Its adversary can sample, request signatures, and query the
two random oracles on arbitrary byte strings. Both the quota and the
test for strong unforgeability refer to the final user's signing log.
-/

noncomputable section
namespace Graft.Rpm

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.MultiUser
open leanSphincs.Transfer leanSphincs.MultiUser.Cover
open scoped Classical

variable {p : Profile} [Layout p] {n r q s : ℕ}

attribute [local irreducible] Search.first Search.run

theorem rom_security [Nonempty (Challenge p)] [Nonempty (WotsWord p)]
    (eth : p.eth) (hr : r ≤ 2^(8*p.msgBytes)) (main : Main p n)
    (hq : ∀ pk, QueryCostAtMost (main pk) advHashCalls q)
    (hs : ∀ pk, QueryCostAtMost (main pk) requestCalls s) :
    Pr{let z ← romExperiment reader.cut (users p n r) main}[z.1 = true] ≤
      romBound p n r (q+p.verifyCalls) := by
  let B := fun pk => Classical.choice (resolve (main pk) ∅ (hq pk) (hs pk))
  let R := fun pk => (B pk).carrier
  let A := fun (i : ∀ pk, R pk) (pk : Public p n) => (B pk).pick (i pk)
  have funds : ∀ i, Funds (A i) q s :=
    fun i => ⟨fun pk => (B pk).direct (i pk),fun pk => (B pk).signs (i pk)⟩
  have eq (S : Seeds n) (H : Table p) :
      value S H (main (pks S H)) ∅ (utility S H r) =
        average fun i => mark (Game.wins (A i) r S H) := by
    let pk := pks S H
    have he := (B pk).same S H [] (utility S H r)
    simp only [log,List.filterMap_nil,List.nil_append] at he
    refine he.trans ?_
    refine Eq.trans ((Cell.field R pk).uniform
      (fun j => output S H ((B pk).pick j) [] (utility S H r))).symm ?_
    exact congrArg average (funext fun i => output_utility S H (A i) r)
  rw [experiment]
  simp only [eq]
  rw [average_comm]
  conv_lhs =>
    arg 1; ext S
    rw [average_comm]
  rw [average_comm,← average_const (α := ∀ pk, R pk) (romBound p n r (q+p.verifyCalls))]
  exact average_mono fun i => Game.typed_security (A i) hr eth (funds i)

end Graft.Rpm
end
end
