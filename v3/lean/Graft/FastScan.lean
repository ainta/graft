module
public import Graft.FastContexts
public import Graft.FastScheme
@[expose] public section
/-!
# Costs of the two rejection loops

Find a successful counter within the prefix. The actually selected
counter may be earlier. Neither loop makes calls after the first hit.
-/
noncomputable section
namespace Graft.Fast
open leanSphincs.Model leanSphincs.Transfer Graft.Correct Expansion
open scoped Classical
variable {p : Profile} [Layout p] {X : Type} {k u v : ℕ} (H : Table p)
    (f : Counter → Algo p (Option X))

def found {X : Type} (H : Table p) (a : Algo p (Option X)) (n : ℕ) :=
  (eval H a ≠ none) ∧ charge H a ≤ n

theorem scan_quick (hf : ∀ i, charge H (f i) = 1)
    (xs : List Counter) (hs : xs.Pairwise (· < ·)) (c : Counter)
    (hc : c ∈ xs) (hit : eval H (f c) ≠ none)
    (lo : ℕ) (hl : ∀ i ∈ xs, lo ≤ i.val) :
    eval H (Search.scan f xs) ≠ none ∧ charge H (Search.scan f xs) + lo ≤ c.val+1 := by
  induction xs generalizing lo with
  | nil => simp at hc
  | cons i xs ih =>
    obtain ⟨hi,ht⟩ := List.pairwise_cons.mp hs
    have hlo := hl i List.mem_cons_self
    have he := hl c hc
    rw [Search.scan,eval_bind,charge_bind,hf]
    cases h : eval H (f i) with
    | some x => simp only [eval_pure,charge_pure]; exact ⟨by simp,by omega⟩
    | none =>
      have hne : c ≠ i := by intro e;subst i;exact hit h
      have hb := ih ht ((List.mem_cons.mp hc).resolve_left hne) (i.val+1) fun j hj => hi j hj
      refine ⟨hb.1,?_⟩
      change 1 + charge H (Search.scan f xs) + lo ≤ _
      omega

theorem run_found (hf : ∀ i, charge H (f i) = 1)
    (ha : ¬ quiet (fun c => eval H (f c)) k) : found H (Search.run f) k := by
  unfold quiet at ha
  push Not at ha
  obtain ⟨c,hc,h⟩ := ha
  obtain ⟨he,hn⟩ := scan_quick H f hf _ (List.pairwise_lt_finRange _) c
    (List.mem_finRange _) h 0 (by intros; omega)
  exact ⟨he,by unfold Search.run; omega⟩

variable [ShortInputs p]
theorem salt_weight (s : Seed) (t : DomainTag) (m : Subject p) :
    Rpm.weight (Input.salt t s m) = 1 := by
  have he : p.eth := ShortInputs.eth
  simp only [Rpm.weight,Input.bytes,List.length_append,Address.header_length,Input.body,
    Bytes.pack_length,Input.usesX,Input.read]
  simp [Profile.msgBytes,he]

variable (π : Rpm.Pi) (hg : ¬ slow p u v π)
include hg

theorem route_ok (pk : PublicKey p) (m : Subject p) (r : Salt) :
    found (Rpm.fixedTable π p) (routeSearch pk m r) u := by
  unfold routeSearch
  apply run_found
  · intro i
    rw [charge_map,charge_ask,weight_trial]
  · intro h
    apply hg
    refine Or.inl ⟨(pk,m,r),?_⟩
    intro c hc
    have he := h c hc
    simp only [eval_map,eval_ask,trial_view] at he
    exact he

theorem word_ok (t : DomainTag) (i : LeafIndex p) (x : Label p) :
    found (Rpm.fixedTable π p) (wordSearch t i x) v := by
  unfold wordSearch
  apply run_found
  · intro c
    rw [charge_map,charge_ask,weight_encode]
  · intro h
    apply hg
    refine Or.inr ⟨(t,i,x),?_⟩
    intro c hc
    have he := h c hc
    simp only [eval_map,eval_ask,encode_view] at he
    exact he

end Graft.Fast
end
end

