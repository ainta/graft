module
public import Graft.FastRows
@[expose] public section

/-!
# Retain a sparse public cache

The key generator computes each upper vertex once. Only the public
authentication levels in the cache are retained. The cache has no counters.
-/
noncomputable section
namespace Graft
open Pos Expansion leanSphincs.Transfer
open scoped Classical
def Profile.keyPerms (p : Profile) := 2^p.a * (p.leafCalls+1)
def Profile.keepDepth (p : Profile) := if p.a ≤ 16 then 11 else 20
def Profile.keep (p : Profile) (k : ℕ) : Prop :=
  k < p.a ∧ p.a - k ≤ p.keepDepth ∧ (p.keepDepth - (p.a-k))%3 = 0

instance (p : Profile) (k : ℕ) : Decidable (p.keep k) := by
  unfold Profile.keep; infer_instance

def Profile.cacheBytes (p : Profile) :=
  (((List.range p.a).filter p.keep).map fun k => 2^(p.a-k)).sum * p.width

namespace Fast

abbrev Cache (p : Profile) := ∀ k : ℕ, p.keep k → Bits (p.a-k) → Label p
abbrev Secret (p : Profile) := SecretKey p × Cache p

variable {p : Profile} [Layout p] (H : Table p)
def retain (L : Labels p) : Cache p := fun k _ i => L (top k i.val)
def finalize (s : Seed) (t : DomainTag) (A : Labels p) :
    PublicKey p × Secret p := (publicKey t A,(s,publicKey t A),retain A)

def generate (p : Profile) [Layout p] (s : Seed) : Algo p (PublicKey p × Secret p) := do
  let t := domain.get (← ask (.derive s))
  finalize s t <$> rows (p:=p) s t p.a le_rfl

theorem generate_eval (s : Seed) (t : DomainTag) (L : Labels p)
    (ht : domainAt H s = t) (h : Resolved s t H L) :
    eval H (generate p s) = finalize s t L := by
  have he := rows_eval H s t L h p.a le_rfl
  let A := eval H (rows (p:=p) s t p.a le_rfl)
  have hr : publicKey t A = publicKey t L :=
    Prod.ext rfl (he p.a le_rfl 0 (by simp))
  have hc : retain A = retain L := by
    funext k hk i
    exact he k (le_of_lt hk.1) i.val i.isLt
  unfold domainAt at ht
  simp only [generate,eval_bind,eval_ask,derive_view,ht,eval_map]
  exact show finalize s t A = finalize s t L from by rw [finalize,hr,hc]; rfl

theorem generates_same (s : Seed) :
    Prod.map id Prod.fst (eval H (generate p s)) = eval H (keygen p s) := by
  let t := domainAt H s
  obtain ⟨L,h⟩ := Dag.resolved_exists s t H
  rw [generate_eval H s t L rfl h,keygen_eval H s t L rfl h]
  rfl

variable [ShortInputs p]
theorem generate_charge (s : Seed) : charge H (generate p s) = p.keyPerms := by
  have hn : Rpm.weight (Input.derive (p:=p) s) = 1 := by
    simp only [Rpm.weight,Input.bytes,List.length_append,Address.header_length,Input.body,
      Bytes.pack_length,Input.usesX]
    rfl
  rw [generate,charge_bind,charge_ask,hn,charge_map,Profile.keyPerms,add_comm]
  simpa only [Nat.sub_self,Nat.pow_zero] using
    rows_charge H s (domain.get (eval H (ask (Input.derive s)))) p.a le_rfl

end Fast
end Graft
end
end
