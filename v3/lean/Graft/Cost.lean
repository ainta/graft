module
public import Graft.Permutation

@[expose] public section

/-!
# An upper bound on the permutation calls of the entire game

One generous bound covers every possible wire input, even an unused
prehash role. Each run charges independent keys and every signing
request, including exhaustion of both counter spaces. This is solely
for the permutation transfer. The attacker's budget is charged by the
official experiment.
-/

noncomputable section
namespace Graft.Rpm

open OracleComp OracleSpec leanSphincs.Model leanSphincs.Transfer
open leanSphincs.MultiUser
open scoped Classical

variable {p : Profile} [Layout p] {n q s r : ℕ} {X : Type}

theorem children_size (p : Profile) [Layout p] (v : Pos) :
    (Pos.children p v).length ≤ 257 := by
  cases v with
  | guard | chain => simp only [Pos.children]; split <;> simp
  | node i l o d x z =>
    have hg : (Pos.guards p i l o d x).length ≤ 255 := by
      unfold Pos.guards
      rw [List.length_map]
      refine (List.length_filter_le _ _).trans ?_
      rw [List.length_range]
      exact (Nat.le_add_left _ _).trans Layout.digits
    have hd : (Pos.descend p i l o d x).length ≤ 2 := by
      unfold Pos.descend
      split
      · rfl
      · split <;> simp
    rw [Pos.children]
    split
    · simp
    · rw [List.length_append]
      exact Nat.add_le_add hg hd
  | leaf => simp only [Pos.children,List.length_map,List.length_range]; exact
      Layout.chains.trans (by decide)
  | _ => simp [Pos.children]

theorem wire_size (x : Input p) :
    x.bytes.length ≤ 2^32 + 500 := by
  have hw : p.width ≤ 32 := by
    have := Layout.bitsMax (p := p)
    unfold Profile.width
    omega
  have hm : p.msgBytes ≤ 48 := by unfold Profile.msgBytes; split <;> decide
  rw [Input.bytes,List.length_append,Address.header_length]
  cases x <;> simp only [Input.body,List.length_append,Bytes.pack_length,
    Bytes.label_length,Bytes.message_size,Bytes.labels_length,Block.length]
  case hash _ b =>
    have := Nat.mul_le_mul (children_size p b.1.val) hw
    omega
  all_goals omega

def maxCall := 2^25

theorem weight_bound (x : Input p) : weight x ≤ maxCall := by
  have hb := wire_size x
  have hr := x.read_bound
  unfold Expansion.maxBytes at hr
  unfold weight maxCall
  split <;> omega

theorem hash_bound (x : Input p) :
    QueryCostAtMost (hash x) (hashPermutationCost reader.len) maxCall := by
  apply QueryCostAtMost.mono _ (weight_bound x)
  cases h : x.usesX <;>
    simp only [hash,weight,h,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero]
  · exact isWeightBound_map _ (isWeightBound_query _ _)
  · exact isWeightBound_map _ (isWeightBound_query _ _)

theorem pi_bound {a : Algo p X} {b : ℕ} (h : Bounded a b) :
    QueryCostAtMost (overPi a) permutationCallCost (maxCall*b) := by
  apply simulateQ_twoHashOverPermutation_cost
  apply isWeightBound_simulateQ hash (fun _ => maxCall * 1) _ _ (h.mul_weight maxCall)
  intro x
  rw [Nat.mul_one]
  exact hash_bound x

def total (p : Profile) (n q s : ℕ) :=
  n * (maxCall * p.keyCalls) + (q + maxCall * p.signCalls * s) + maxCall * p.verifyCalls

theorem game_cost (r : ℕ) (main : PiMain p n)
    (hq : ∀ pk, QueryCostAtMost (main pk) ownCalls q)
    (hs : ∀ pk, QueryCostAtMost (main pk) signingRequests s) :
    QueryCostAtMost (forgeryGameWithWin
      ((users p n r).overPermutation Bytes.digest reader.len reader.rd) main)
      permutationCallCost (total p n q s) := by
  rw [← users_eq]
  refine forgeryGameWithWin_cost _ main (fun S => ?_) (fun sk req => ?_)
    (fun pk f => ?_) hq hs
  · exact isWeightBound_map _ (queryCostAtMost_mOfFn _ _ n _
      (fun u => pi_bound (keygen_bound (p := p) (S u))))
  · exact pi_bound (sign_bound (sk req.1) req.2)
  · exact pi_bound (verify_bound (pk f.1) f.2.2 f.2.1)

end Graft.Rpm
end
end
