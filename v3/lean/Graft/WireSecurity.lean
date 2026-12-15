module
public import Graft.WireRun

@[expose] public section

/-!
# Strong unforgeability of the byte scheme

The reduction translates each request to the typed message and maps
responses back to bytes. Canonical parsing makes the final signature
unambiguous. An unparseable forgery is never accepted. A winning run
therefore gives a typed winning run with exactly the same query counts.
-/

noncomputable section
namespace Graft.Wire
open leanSphincs.Model leanSphincs.Transfer leanSphincs.Signing leanSphincs.MultiUser
open OracleComp OracleSpec ENNReal

variable {Seed₀ Seed₁ PK SK M₀ M₁ Sig : Type} {n : ℕ}
variable (old : SignatureScheme Seed₀ PK SK M₀ Sig)
  (se : Seed₁ ≃ Seed₀) (me : M₁ ≃ M₀) (k : Field PK) (s : Field Sig)
  (fallback : Sig)

/-- A placeholder is only used when the claimed forgery is malformed,
in which case the byte verifier returns false. -/
def unpack (z : Fin n × M₁ × Bytes) : Fin n × M₀ × Sig :=
  (z.1,me z.2.1,(s.get z.2.2).getD fallback)

def reduction (a : Adversary n Bytes M₁ Bytes) : Adversary n PK M₀ Sig :=
  fun pk => unpack me s fallback <$>
    simulateQ (convert me s n) (a (fun i => k.put (pk i)))

abbrev Keys (n : ℕ) (P S : Type) := Fin n → (P × S) × ℕ

def coupled (a : Adversary n Bytes M₁ Bytes) (keys : Keys n PK SK) :=
  (simulateQ (countedOracles old fun i => (keys i).1.2)
    (simulateQ (convert me s n) (a fun i => k.put (keys i).1.1))).run ([],0)

def wins (budget : QueryCounts → Prop) (z : GameResult × Fin n) :=
  z.1.won = true ∧ budget z.1.counts

variable [DecidableEq M₀] [DecidableEq Sig] [DecidableEq M₁]

theorem byte_game (a : Adversary n Bytes M₁ Bytes) :
    usersGame (encode old se me k s) a =
      (Fin.mOfFn n (fun _ => userKeys old) >>= fun keys =>
        coupled old me k s a keys >>= fun z =>
          usersTail (encode old se me k s) (fun i => showKey k (keys i)) (showRun me s z)) := by
  rw [usersGame]
  simp only [userKeys_encode,mOfFn_map,bind_map_left]
  refine bind_congr fun keys => ?_
  have h := run_encode old se me k s (fun i => (keys i).1.2)
    (a fun i => k.put (keys i).1.1) [] 0
  rw [showLog_nil] at h
  unfold coupled
  rw [← bind_map_left (showRun me s),← h]
  rfl

theorem typed_game (a : Adversary n Bytes M₁ Bytes) :
    usersGame old (reduction me k s fallback a) =
      (Fin.mOfFn n (fun _ => userKeys old) >>= fun keys =>
        coupled old me k s a keys >>= fun z =>
          usersTail old keys (unpack me s fallback z.1,z.2)) := by
  simp only [usersGame,reduction,simulateQ_map,StateT.run_map,bind_map_left,coupled]

theorem tail_le (π : Equiv.Perm KeccakState) (budget : QueryCounts → Prop)
    (keys : Keys n PK SK) (z : (Fin n × M₁ × Bytes) × Record n M₀ Sig × QueryCounts) :
    Pr{let v ← simulateQ (permutationImpl π)
        (usersTail (encode old se me k s) (fun i => showKey k (keys i))
          (showRun me s z))}[wins budget v] ≤
    Pr{let v ← simulateQ (permutationImpl π)
        (usersTail old keys (unpack me s fallback z.1,z.2))}[wins budget v] := by
  obtain ⟨⟨u,m,bs⟩,L,C⟩ := z
  cases he : s.get bs with
  | none =>
    have hv (pk : PK) : (encode old se me k s).verify (k.put pk) m bs = pure false := by
      simp only [encode,Field.roundtrip,he]
    simp only [usersTail,showKey,showRun,hv,withQueryCost_pure,pure_bind,simulateQ_pure]
    simp [wins]
  | some σ =>
    have hb := (s.canonical bs σ).mp he
    subst bs
    simp only [usersTail,showKey,showRun,unpack,Field.roundtrip,Option.getD_some,
      verify_encoded,simulateQ_bind]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ ?_
    intro v
    simp only [simulateQ_pure]
    refine prEvent_pure_le ?_
    simp only [wins,Bool.and_eq_true]
    rintro ⟨⟨hv,hfresh⟩,hb⟩
    refine ⟨⟨hv,?_⟩,?_⟩
    · exact decide_eq_true (fun hr => (of_decide_eq_true hfresh) (repeated me s L u m σ hr))
    · erw [count_target me s L u] at hb
      exact hb

theorem game_le (π : Equiv.Perm KeccakState) (budget : QueryCounts → Prop)
    (a : Adversary n Bytes M₁ Bytes) :
    Pr{let v ← simulateQ (permutationImpl π)
        (usersGame (encode old se me k s) a)}[wins budget v] ≤
    Pr{let v ← simulateQ (permutationImpl π)
        (usersGame old (reduction me k s fallback a))}[wins budget v] := by
  rw [byte_game,typed_game,simulateQ_bind,simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ ?_
  intro keys
  rw [simulateQ_bind,simulateQ_bind]
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ (tail_le old se me k s fallback π budget keys)

theorem advantage_le (bounds : List (Finset QueryKind × ℕ)) (mode : Finset QueryKind)
    (q : ℕ) (a : Adversary n Bytes M₁ Bytes) :
    advantage (encode old se me k s) bounds mode q a ≤
      advantage old bounds mode q (reduction me k s fallback a) := by
  unfold advantage
  refine prEvent_runWithRandomPermutation_le _ _ _ _ ?_
  intro π
  rw [forgeryGame_eq_users,forgeryGame_eq_users,simulateQ_map,simulateQ_map,prEvent_map,prEvent_map]
  exact game_le old se me k s fallback π
    (fun C => C.work mode ≤ q ∧ ∀ b ∈ bounds, C.work b.1 ≤ b.2) a

include fallback in
theorem encoded_security {users bits : ℕ} {bounds : List (Finset QueryKind × ℕ)}
    {mode : Finset QueryKind} (h : StronglyUnforgeable old users bounds mode bits) :
    StronglyUnforgeable (encode old se me k s) users bounds mode bits := by
  intro n hn hu q hq a
  exact (advantage_le old se me k s fallback bounds mode q a).trans (h n hn hu q hq _)

open scoped Classical in
theorem security (p : Profile) [Layout p] (eth : p.eth) {users bits : ℕ}
    {bounds : List (Finset QueryKind × ℕ)} {mode : Finset QueryKind}
    (h : StronglyUnforgeable (Rpm.scheme p) users bounds mode bits) :
    StronglyUnforgeable (scheme p eth) users bounds mode bits :=
  encoded_security _ _ _ _ _ (zero p) h

end Graft.Wire
end
end
