module
public import Graft.FastScan
@[expose] public section
/-!
# Work of a successful cached signature

Apart from two rejection searches, the bound consists of one salt,
all the hashes of a single lower group, WOTS openings and repairs for
the sparse public authentication path.
-/
noncomputable section
namespace Graft
open Pos Expansion leanSphincs.Transfer
open scoped Classical

def Profile.staticSign (p : Profile) :=
  1 + p.groupCalls + p.openCalls + p.authCalls
def Profile.signLimit (p : Profile) (u v : ℕ) := p.staticSign + u + v

namespace Fast
variable {p : Profile} [Layout p] [ShortInputs p] {u v : ℕ}
variable (s : Seed) (t : DomainTag) (C : Cache p)
variable (H : Table p)

theorem emit_time (r : Salt) (c : Counter) (a : Challenge p) (A : Labels p)
    (z : WordSearch p) (hz : z ≠ none) :
    found H (emit s t C r c a A z) (p.openCalls+p.authCalls) := by
  rcases z with _|⟨j,w⟩
  · exact absurd rfl hz
  simp only [found,emit,eval_bind,eval_pure,reduceCtorEq,ne_eq,not_false_eq_true,
    charge_bind,chains_charge,path_charge,charge_pure,Nat.add_zero,le_refl,and_self]

variable (π : Rpm.Pi) (hg : ¬ slow p u v π)
include hg

theorem complete_time (r : Salt) (z : RouteSearch p) (hz : z ≠ none) :
    found (Rpm.fixedTable π p) (completeRoute s t C r z)
        (p.groupCalls+v+(p.openCalls+p.authCalls)) := by
  rcases z with _|⟨c,a⟩
  · exact absurd rfl hz
  let H := Rpm.fixedTable π p
  let A := eval H (build s t (leafIndex a))
  let x := A (encoded p (group p a))
  let j := eval H (wordSearch t (leafIndex a) x)
  have hw := word_ok π hg t (leafIndex a) x
  have he := emit_time s t C H r c a A j hw.1
  unfold found
  rw [completeRoute,eval_bind,eval_bind,charge_bind,charge_bind]
  refine ⟨he.1,?_⟩
  rw [Nat.add_assoc p.groupCalls]
  exact Nat.add_le_add (build_charge H s t _) (Nat.add_le_add hw.2 he.2)

theorem sign_time (sk : Secret p) (m : Tx p) :
    found (Rpm.fixedTable π p) (sign sk m) (p.signLimit u v) := by
  let H := Rpm.fixedTable π p
  let y := eval H (subject m)
  let saltQ := Input.salt sk.1.2.1 sk.1.1 y
  let r := salt.get (eval H (ask saltQ))
  have hr := route_ok π hg sk.1.2 y r
  have ht := complete_time sk.1.1 sk.1.2.1 sk.2 π hg r _ hr.1
  have h0 : charge H (subject m) = 0 := by simp only [charge,subject_fixed,List.map_nil,List.sum_nil]
  unfold found
  rw [sign,eval_bind,eval_bind,eval_bind,charge_bind,charge_bind,charge_bind,charge_ask,
    salt_weight,h0]
  refine ⟨ht.1,?_⟩
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hr.2 ht.2) 1) 0).trans ?_
  unfold Profile.signLimit Profile.staticSign
  omega

end Fast
end Graft
end
end

