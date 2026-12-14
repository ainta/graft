module
public import Graft.WireScheme

@[expose] public section

/-!
# The adaptive adversary and the counted signing oracle

The byte-level adversary's coins and direct permutation queries pass
through. A signing request is translated to the typed message and its
answer is re-encoded. Every count and every log entry is preserved,
including repetitions and signing failures.
-/

noncomputable section
namespace Graft.Wire
open leanSphincs.Model leanSphincs.Transfer leanSphincs.Signing
open OracleComp OracleSpec

variable {Seed₀ Seed₁ PK SK M₀ M₁ Sig : Type} {n : ℕ}
variable (old : SignatureScheme Seed₀ PK SK M₀ Sig)
  (se : Seed₁ ≃ Seed₀) (me : M₁ ≃ M₀) (k : Field PK) (s : Field Sig)

def showKey (x : (PK × SK) × ℕ) : (Bytes × SK) × ℕ := ((k.put x.1.1,x.1.2),x.2)

theorem userKeys_encode : userKeys (encode old se me k s) = showKey k <$> userKeys old := by
  have hm : (liftM (se.symm <$> old.sampleSeed) : OracleComp RandomPermutationOracles Seed₁) =
      se.symm <$> (liftM old.sampleSeed : OracleComp RandomPermutationOracles Seed₀) :=
    OracleComp.liftComp_map _ _ _
  simp only [userKeys,encode,hm,bind_map_left,Equiv.apply_symm_apply,withQueryCost_map,map_bind]
  rfl

abbrev Record (n : ℕ) (M S : Type) := QueryLog (SigningOracle n M S)

def showLog (L : Record n M₀ Sig) : Record n M₁ Bytes :=
  L.map fun e => ⟨(e.1.1,me.symm e.1.2),Option.map s.put e.2⟩

@[simp] theorem showLog_nil : showLog (n := n) me s [] = [] := rfl

theorem showLog_push (L : Record n M₀ Sig) (u : Fin n) (m : M₁) (a : Option Sig) :
    showLog me s (L ++ [⟨(u,me m),a⟩]) = showLog me s L ++ [⟨(u,m),a.map s.put⟩] := by
  simp [showLog]

theorem count_target (L : Record n M₀ Sig) (u : Fin n) :
    (showLog me s L).countP (fun e => e.1.1 = u) = L.countP (fun e => e.1.1 = u) := by
  rw [showLog,List.countP_map]
  rfl

theorem repeated (L : Record n M₀ Sig) (u : Fin n) (m : M₁) (σ : Sig)
    (h : ∃ e ∈ L, e.1 = (u,me m) ∧ e.2 = some σ) :
    ∃ e ∈ showLog me s L, e.1 = (u,m) ∧ e.2 = some (s.put σ) := by
  obtain ⟨⟨⟨i,x⟩,r⟩,he,hx,hr⟩ := h
  change (i,x) = (u,me m) at hx
  change r = some σ at hr
  cases hx
  subst r
  rw [showLog]
  refine ⟨_,List.mem_map_of_mem he,?_,rfl⟩
  exact Prod.ext rfl (me.symm_apply_apply _)

abbrev Oracles (n : ℕ) (M S : Type) := RandomPermutationOracles + SigningOracle n M S

def convert (n : ℕ) : QueryImpl (Oracles n M₁ Bytes) (OracleComp (Oracles n M₀ Sig)) :=
  translate (fun m => (m.1,me m.2)) (Option.map s.put)

variable {A : Type}

theorem convert_inl (t : RandomPermutationOracles.Domain)
    (f : RandomPermutationOracles.Range t → OracleComp (Oracles n M₁ Bytes) A) :
    simulateQ (convert me s n) (liftM ((Oracles n M₁ Bytes).query (.inl t)) >>= f) =
    (liftM ((Oracles n M₀ Sig).query (.inl t)) >>= fun a => simulateQ (convert me s n) (f a)) := by
  rw [simulateQ_bind,simulateQ_spec_query]
  rfl

theorem convert_inr (u : Fin n) (m : M₁)
    (f : Option Bytes → OracleComp (Oracles n M₁ Bytes) A) :
    simulateQ (convert me s n) (liftM ((Oracles n M₁ Bytes).query (.inr (u,m))) >>= f) =
    (liftM ((Oracles n M₀ Sig).query (.inr (u,me m))) >>= fun a =>
      simulateQ (convert me s n) (f (Option.map s.put a))) := by
  rw [simulateQ_bind,simulateQ_spec_query]
  simp [convert,translate]

def showRun (z : A × Record n M₀ Sig × QueryCounts) : A × Record n M₁ Bytes × QueryCounts :=
  (z.1,showLog me s z.2.1,z.2.2)

theorem run_encode (secret : Fin n → SK) (a : OracleComp (Oracles n M₁ Bytes) A)
    (L : Record n M₀ Sig) (C : QueryCounts) :
    (simulateQ (countedOracles (encode old se me k s) secret) a).run (showLog me s L,C) =
      showRun me s <$>
      (simulateQ (countedOracles old secret) (simulateQ (convert me s n) a)).run (L,C) := by
  induction a using OracleComp.inductionOn generalizing L C with
  | pure x => simp [showRun]
  | query_bind t f ih =>
    rcases t with t | ⟨u,m⟩
    · rw [usersRun_query_bind_inl,convert_inl,usersRun_query_bind_inl,map_bind]
      exact bind_congr fun y => ih y _ _
    · rw [usersRun_query_bind_inr,convert_inr,usersRun_query_bind_inr,map_bind]
      have he : (encode old se me k s).sign (secret u) m =
          Option.map s.put <$> old.sign (secret u) (me m) := rfl
      rw [he,withQueryCost_map,bind_map_left]
      refine bind_congr fun y => ?_
      rw [← showLog_push]
      exact ih (Option.map s.put y.1) _ _

end Graft.Wire
end
end
