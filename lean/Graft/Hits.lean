module
public import Graft.Shadow

@[expose] public section

/-!
# Bad events and their local consequences

The baseline function is sampled independently of all private rows. Its
fresh hits are charged even if the answer actually returned to the
adversary came from a programmed input. On the complement, a matching
answer must be a programmed one. The user is identified by distinctness
at the relevant label, vector or public key.
-/

noncomputable section
namespace Graft
open Vault Pos Expansion
open scoped Classical

variable {p : Profile} [Layout p] {n r : ℕ}

def calls (P : Past p n) : List (Input p) := P.filterMap Sum.getLeft?

theorem call_mem {q : Input p} {P : Past p n} : q ∈ calls P ↔ .inl q ∈ P := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := List.mem_filterMap.mp h
    cases x with
    | inl x => exact (Option.some.inj he : x = q) ▸ hx
    | inr => contradiction
  · exact fun h => List.mem_filterMap.mpr ⟨.inl q,h,rfl⟩

def Across {X : Type} (P : List X) (f : List X → X → Prop) : Prop :=
  ∀ Q x, Q ++ [x] <+: P → f Q x

theorem prefix_of_mem {X : Type} {P : List X} {x : X} (h : x ∈ P) :
    ∃ Q, Q ++ [x] <+: P := by
  obtain ⟨Q,R,rfl⟩ := List.mem_iff_append.mp h
  exact ⟨Q,R,by simp⟩

theorem prefix_before {X : Type} {P Q : List X} {x : X} (h : Q ++ [x] <+: P) : Q <+: P :=
  (List.prefix_append _ _).trans h

theorem prefix_member {X : Type} {P Q : List X} {x : X} (h : Q ++ [x] <+: P) : x ∈ P :=
  h.subset (List.mem_append_right _ List.mem_cons_self)

namespace World

variable (w : World p n) (P : Past p n) (u : Fin n) (hr : r ≤ 2^(8*p.msgBytes))

def outputHit : Input p → Prop
  | .hash t b => tag w.K u = t ∧
      (digest p).get (w.H (.hash t b)) = labels w.K u b.1.val
  | _ => False

def vectorHit : Input p → Prop
  | .encode t i x c => tag w.K u = t ∧
      ∃ y, (encoding w.K u i).map Prod.snd = some y ∧ wotsAtHash w.H t i x c = some y
  | _ => False

def chosen (key : PublicKey p) :=
  pk w.K u = key ∧ ∀ v, pk w.K v = key → v = u

def routeHit : Input p → Prop
  | .trial key m s c => ∃ v, w.chosen v key ∧
      ∃ a, trialAt w.H key m s c = some a ∧ Covered p (List.ofFn (w.plan hr v)) a
  | _ => False

def NoHit (q : Input p) :=
  (∀ v, ¬w.outputHit v q ∧ ¬w.vectorHit v q) ∧ ¬w.routeHit hr q

def Unguessed :=
  ∀ Q q, Q ++ [.inl q] <+: P → w.NoGuess Q q

def Unhit := ∀ q ∈ calls P, w.NoHit hr q

theorem candidate_mono {P Q : Past p n} (h : Q <+: P)
    {q : Input p} {k : Key p n} (hc : w.candidate Q q k) : w.candidate P q k := by
  cases q <;> simp only [candidate] at hc ⊢
  case hash => exact ⟨hc.1,hc.2.1,hc.2.2.1,fun v hv => w.visible_mono _ h (hc.2.2.2 v hv)⟩
  case encode => exact hc
  case trial =>
    obtain ⟨j,hj,hp,hs,ha,hac⟩ := hc
    exact ⟨j,hj,hp,hs,assignment_mono _ _ h ha,hac⟩

variable [Nonempty (WotsWord p)]

theorem explain (hd : Distinct w.seeds w.K) (hg : w.Unguessed P)
    (q : Input p) (hq : q ∈ calls P) :
    w.swapped P q = w.H q ∨ ∃ k, w.candidate P q k ∧ w.swapped P q = w.K k := by
  obtain ⟨Q,he⟩ := prefix_of_mem (call_mem.mp hq)
  have hb := prefix_before he
  rw [← w.reply_eq Q hb hd (hg Q q he)]
  unfold reply
  split
  · rename_i hk
    exact Or.inr ⟨hk.choose,w.candidate_mono hb hk.choose_spec,rfl⟩
  · exact Or.inl rfl

theorem forced (hd : Distinct w.seeds w.K) (hg : w.Unguessed P) (hn : w.Unhit P hr) :
    Forced (tag w.K u) (labels w.K u) (w.visible P u) (w.swapped P) (calls P) := by
  intro b hb he
  rcases w.explain P hd hg _ hb with h|⟨⟨v,k⟩,hc,h⟩
  · rw [h] at he
    exact False.elim (((hn _ hb).1 u).1 ⟨rfl,he⟩)
  · simp only [candidate] at hc
    obtain ⟨rfl,ht,hb',hv⟩ := hc
    rw [h] at he
    have hy : labels w.K v b.1.val = labels w.K u b.1.val := by
      rw [labels_site]; exact he
    have huv := hd.vertex v u ht b.1.val b.1.property.1 hy
    subst v
    exact ⟨hb'.symm,hv⟩

theorem vector_bound (hd : Distinct w.seeds w.K) (hg : w.Unguessed P) (hn : w.Unhit P hr) :
    VectorBound (tag w.K u) (labels w.K u) (encoding w.K u) (w.swapped P) (calls P) := by
  intro i x c y hq hy he
  unfold wotsAtHash at he
  rcases w.explain P hd hg _ hq with h|⟨⟨v,k⟩,hc,h⟩
  · rw [h] at he
    exact False.elim (((hn _ hq).1 u).2 ⟨rfl,y,hy,he⟩)
  · simp only [candidate] at hc
    obtain ⟨rfl,ht,hx,ha⟩ := hc
    rw [h] at he
    have hw : encoding w.K v i = some (c,y) := Search.first_some.mpr ⟨ha,he⟩
    have hv : (encoding w.K v i).map Prod.snd = some y := by rw [hw]; rfl
    have huv := hd.vector v u ht i y hv hy
    subst v
    exact ⟨hx.symm,hw⟩

def received (msg : Tx p) : RouteSearch p :=
  if eval w.H (subject msg) ∈ (book w.H P u).val
  then accepted w.K u (slot w.H P u msg)
  else none

theorem received_entry (msg : Tx p) {j : Subject p}
    (ha : assignment w.H P u j = some (eval w.H (subject msg))) :
    w.received P u msg = accepted w.K u j := by
  have hm := assignment_mem _ _ _ ha
  have hs := assignment_slot w.H P u msg
  have he := assignment_unique w.H (P ++ [.inr (u,msg)]) u _ _ _
    (assignment_mono _ _ (List.prefix_append _ _) ha) hs
  rw [received,ite_eq_left hm,he]

theorem trial_bound (hd : Distinct w.seeds w.K) (hg : w.Unguessed P) (hn : w.Unhit P hr)
    (hq : requests P u ≤ r) (msg : Tx p) :
    TrialBound (pk w.K u) (eval w.H (subject msg))
      (saltFor w.K u (eval w.H (subject msg))) (w.received P u msg)
      (w.hist P u) (w.swapped P) (calls P) := by
  intro s c a hq' he hcov
  unfold trialAt at he
  rcases w.explain P hd hg _ hq' with h|⟨⟨v,k⟩,hc,h⟩
  · rw [h] at he
    exact False.elim ((hn _ hq').2 ⟨u,⟨rfl,fun _ h => hd.pk h⟩,a,he,
      covered_mono p (w.hist_plan P u hr hq) hcov⟩)
  · simp only [candidate] at hc
    obtain ⟨j,rfl,hpk,hs,ha,hac⟩ := hc
    rw [h] at he
    obtain rfl := hd.pk hpk
    rw [received_entry _ _ _ _ ha]
    exact ⟨hs.symm,Search.first_some.mpr ⟨hac,he⟩⟩

end World
end Graft
end
end
