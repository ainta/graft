module
public import Graft.Resample

@[expose] public section

/-!
# Programming a random oracle with finite, transcript-dependent data

Each private entry has a prescribed input or no input. Which input it
has can depend on earlier entries. For example a search programs trial
number k only if all previous trials failed. An allocation of message
searches to distinct signing requests may also depend on the transcript.

Swap the programmed entries with the independent oracle entries at
their prescribed inputs. Given the transcript and the swapped tables
the original entries can be recovered in rank order. This gives an
injection on good runs, with no sampling assumption about an adaptive
stopping time.
-/

namespace Graft

open leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

structure Program (K D R : Type) where
  atKey : (K → R) → K → Option D
  rank : K → ℕ
  prior : ∀ u v k, (∀ j, rank j < rank k → u j = v j) → atKey u k = atKey v k

namespace Program

variable {K D R : Type} (p : Program K D R)

/-- Distinct active entries occupy distinct oracle inputs. -/
def Separated (u : K → R) : Prop :=
  ∀ i j x, p.atKey u i = some x → p.atKey u j = some x → i = j

noncomputable def oracle (u : K → R) (h : D → R) (x : D) : R :=
  if hx : ∃ k, p.atKey u k = some x then u hx.choose else h x

def spare (u : K → R) (h : D → R) (k : K) : R :=
  ((p.atKey u k).map h).getD (u k)

theorem assigned {u : K → R} (hs : p.Separated u) (h : D → R) {k : K} {x : D}
    (hk : p.atKey u k = some x) : p.oracle u h x = u k := by
  have hx : ∃ i, p.atKey u i = some x := ⟨k,hk⟩
  unfold oracle
  rw [dite_eq_left hx, hs _ _ _ hx.choose_spec hk]

theorem unassigned {u : K → R} (h : D → R) {x : D}
    (hx : ¬∃ k, p.atKey u k = some x) : p.oracle u h x = h x := by
  unfold oracle
  rw [dite_eq_right hx]

/-- Recover the private table by looking up each entry in the oracle
or in the spare table, as determined by earlier entries. -/
theorem recover {u v : K → R} {g h : D → R}
    (hu : p.Separated u) (hv : p.Separated v)
    (ho : p.oracle u g = p.oracle v h) (hs : p.spare u g = p.spare v h) : u = v := by
  have aux : ∀ n, ∀ i, p.rank i < n → u i = v i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      have he := p.prior u v i (fun j hj => ih j (by omega))
      cases hx : p.atKey v i with
      | none =>
        have hh := congrFun hs i
        simpa only [spare, he, hx, Option.map_none, Option.getD_none] using hh
      | some x =>
        rw [← p.assigned hu g (he.trans hx), ← p.assigned hv h hx, ho]
  exact funext fun i => aux (p.rank i + 1) i (by omega)

/-- After the private table is recovered every entry of the underlying
oracle is available as well. -/
theorem inj {u v : K → R} {g h : D → R}
    (hu : p.Separated u) (hv : p.Separated v)
    (ho : p.oracle u g = p.oracle v h) (hs : p.spare u g = p.spare v h) :
    u = v ∧ g = h := by
  obtain rfl := p.recover hu hv ho hs
  refine ⟨rfl, funext fun x => ?_⟩
  by_cases hx : ∃ k, p.atKey u k = some x
  · obtain ⟨k,hk⟩ := hx
    simpa [spare, hk] using congrFun hs k
  · rw [← p.unassigned (u := u) g hx, ← p.unassigned (u := u) h hx, ho]

/-- The comparison and true experiments use the same amount of randomness.
The spare table is ignored by the true experiment. -/
abbrev Coins (E K D R : Type) := E × (K → R) × (D → R)

variable {E T : Type}

noncomputable def swap (plan : E → T → Program K D R)
    (trace : Coins E K D R → T) (w : Coins E K D R) : Coins E K D R :=
  let P := plan w.1 (trace w)
  (w.1, P.spare w.2.1 w.2.2, P.oracle w.2.1 w.2.2)

variable [Fintype E] [Fintype K] [Fintype D] [Fintype R]
    [DecidableEq K] [DecidableEq D] [Nonempty R]

/-- End-to-end comparison at the level of deterministic finite games.
The trace of a good comparison run must be readable from the corresponding
true run, so the trace-dependent program is determined there. -/
theorem compare (plan : E → T → Program K D R)
    (trace : Coins E K D R → T) (observe : E → (D → R) → T)
    (win : E → (D → R) → Prop) (bad : Coins E K D R → Prop)
    (sep : ∀ w, ¬bad w → (plan w.1 (trace w)).Separated w.2.1)
    (agree : ∀ w, ¬bad w →
      let o := (plan w.1 (trace w)).oracle w.2.1 w.2.2
      trace w = observe w.1 o ∧ ¬win w.1 o) :
    average (fun e => average (fun h => mark (win e h))) ≤
      average (fun w => mark (bad w)) := by
  let real : Coins E K D R → Prop := fun w => win w.1 w.2.2
  have hreal : average (fun w => mark (real w)) =
      average (fun e => average (fun h => mark (win e h))) := by
    rw [average_prod]
    refine congrArg average (funext fun e => ?_)
    rw [average_prod]
    exact average_const (α := K → R) (average (fun h => mark (win e h)))
  rw [← hreal]
  refine probability_le_of_injection real bad (swap plan trace)
    (fun w hw => (agree w hw).2) ?_
  rintro ⟨e,u,g⟩ h ⟨e',v,g'⟩ h' heq
  obtain ⟨rfl, heq⟩ := Prod.mk.inj heq
  obtain ⟨hs,ho⟩ := Prod.mk.inj heq
  have ht : trace (e,u,g) = trace (e,v,g') :=
    (agree _ h).1.trans ((congrArg (observe e) ho).trans (agree _ h').1.symm)
  have hx := sep _ h
  dsimp only at hx hs ho
  rw [ht] at hx hs ho
  obtain ⟨rfl,rfl⟩ := (plan e (trace (e,v,g'))).inj hx (sep _ h') ho hs
  rfl

end Program
end Graft

end
