module
public import Graft.FastScheme
@[expose] public section
/-!
# Adaptive signing transcripts

Under a fixed permutation, couple the two computations using the same
seeds. The signed message, answer, log and costs seen by every adaptive
continuation agree. Internal key-generation and signing counts can change.
-/
noncomputable section
namespace Graft.Fast
open leanSphincs.Model leanSphincs.Transfer leanSphincs.Signing leanSphincs.MultiUser
open OracleComp OracleSpec ENNReal
open scoped Classical

def same (c d : QueryCounts) : Prop :=
  ∀ j, j ≠ .keygen → j ≠ .signer → c j = d j

def publicMode (mode : Finset QueryKind) : Prop :=
  .keygen ∉ mode ∧ .signer ∉ mode

theorem same.plus {c d : QueryCounts} (h : same c d) (x : QueryCounts) :
    same (c+x) (d+x) := by
  intro j h₁ h₂
  simp only [Pi.add_apply,h j h₁ h₂]

theorem same.hidden {c d : QueryCounts} (h : same c d) (k : QueryKind)
    (hk : k = .keygen ∨ k = .signer) (m n : ℕ) :
    same (c+QueryCounts.single k m) (d+QueryCounts.single k n) := by
  intro j h₁ h₂
  have ne : j ≠ k := by rcases hk with rfl|rfl <;> assumption
  simp only [Pi.add_apply,h j h₁ h₂,QueryCounts.single,Pi.single_eq_of_ne ne]

theorem same.work {c d : QueryCounts} (h : same c d)
    {mode : Finset QueryKind} (he : publicMode mode) :
    c.work mode = d.work mode := by
  exact Finset.sum_congr rfl fun j hj =>
    h j (fun eq => he.1 (eq ▸ hj)) (fun eq => he.2 (eq ▸ hj))

variable {p : Profile} [Layout p] {n : ℕ} {X : Type} (π : Rpm.Pi)
variable (seeds : Fin n → Seed)

def eagerKeys (p : Profile) [Layout p] : Wire.Keys n (PublicKey p) (SecretKey p) :=
  fun u => (eval (Rpm.fixedTable π p) (keygen p (seeds u)),
      charge (Rpm.fixedTable π p) (keygen p (seeds u)))

def cachedKeys (p : Profile) [Layout p] : Wire.Keys n (PublicKey p) (Secret p) :=
  fun u => (eval (Rpm.fixedTable π p) (generate p (seeds u)),
      charge (Rpm.fixedTable π p) (generate p (seeds u)))

abbrev Output (n : ℕ) := GameResult × Fin n
abbrev History (p : Profile) (n : ℕ) := Wire.Record n (Tx p) (Signature p)
abbrev Continuation (p : Profile) (n : ℕ) (X : Type) :=
  X × History p n × QueryCounts → OracleComp RandomPermutationOracles (Output n)

theorem phase (E : Output n → Prop) (f g : Continuation p n X)
    (post : ∀ x l c d, same c d →
        Pr{let z ← simulateQ (permutationImpl π) (f (x,l,c))}[E z] ≤
        Pr{let z ← simulateQ (permutationImpl π) (g (x,l,d))}[E z])
    (a : OracleComp (Wire.Oracles n (Tx p) (Signature p)) X)
    (l : History p n) (c d : QueryCounts) (h : same c d) :
    Pr{let z ← simulateQ (permutationImpl π) (
      (simulateQ (countedOracles (typed p) (fun u => (cachedKeys π seeds p u).1.2)) a).run (l,c)
        >>= f)}[E z] ≤
    Pr{let z ← simulateQ (permutationImpl π) (
      (simulateQ (countedOracles (Rpm.scheme p) (fun u => (eagerKeys π seeds p u).1.2)) a).run (l,d)
        >>= g)}[E z] := by
  induction a using OracleComp.inductionOn generalizing l c d with
  | pure x => simpa using post x l c d h
  | query_bind j k ih =>
    rcases j with j|⟨u,m⟩
    · rw [usersRun_query_bind_inl,usersRun_query_bind_inl,bind_assoc,bind_assoc,
        simulateQ_bind,simulateQ_bind]
      exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun y => ih y _ _ _ (h.plus _)
    · have he := (agrees (p:=p) (Rpm.fixedTable π p) (seeds u) m).2
      rw [usersRun_query_bind_inr,usersRun_query_bind_inr,bind_assoc,bind_assoc,
        simulateQ_bind,simulateQ_bind]
      simp only [typed,Rpm.scheme,cachedKeys,eagerKeys,counted,pure_bind,he]
      exact ih _ _ _ _ ((h.plus _).hidden _ (Or.inr rfl) _ _)

end Graft.Fast
end
end

