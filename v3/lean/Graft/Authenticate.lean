module
public import Graft.Verify

@[expose] public section

/-!
# Deterministic authentication reduction

For a successful forgery, follow the verification circuit backwards. If
no structural query guesses a hidden input or hits a prescribed output
at a different input, the top part forces the known one-time vector.
A hit on that vector must then identify its original child and counter.
The lower part forces coverage, so the message trial must already have
been accepted on that subject. These three local checks will be proved
for the shadow experiment outside explicit bad events.
-/

noncomputable section
namespace Graft
open Pos
open scoped Classical

variable {p : Profile} [Layout p]

abbrev WordSearch (p : Profile) := Option (Counter × WotsWord p)
abbrev RouteSearch (p : Profile) := Option (Counter × Challenge p)
abbrev Encoding (p : Profile) := LeafIndex p → WordSearch p

def codes (w : Encoding p) : Codes p :=
  fun i => if hi : i < 2^p.a then (w ⟨i,hi⟩).map Prod.snd else none

@[simp] theorem codes_index (w : Encoding p) (i : LeafIndex p) :
    codes w i.val = (w i).map Prod.snd := by
  simp only [codes,dite_eq_left i.isLt]

def publicKey (t : DomainTag) (L : Labels p) : PublicKey p := (t,L (root p))

def emitted (L : Labels p) (w : Encoding p) (r : Salt) (v : RouteSearch p) :
    Option (Signature p) := do
  let (c,a) ← v
  let (j,y) ← w (leafIndex a)
  pure (signFields L r c a j y)

def VectorBound (t : DomainTag) (L : Labels p) (w : Encoding p) (H : Table p)
    (qs : List (Input p)) : Prop :=
  ∀ i x c y, Input.encode t i x c ∈ qs →
    (w i).map Prod.snd = some y → wotsAtHash H t i x c = some y →
    x = L (encoded p i.val) ∧ w i = some (c,y)

def TrialBound (pk : PublicKey p) (m : Subject p) (r : Salt) (v : RouteSearch p)
    (hist : History p) (H : Table p) (qs : List (Input p)) : Prop :=
  ∀ s c a, Input.trial pk m s c ∈ qs → trialAt H pk m s c = some a → Covered p hist a →
    s = r ∧ v = some (c,a)

theorem authenticate (t : DomainTag) (L : Labels p) (w : Encoding p)
    (r : Salt) (v : RouteSearch p) (hist : History p) (H : Table p)
    (msg : Tx p) (σ : Signature p) (qs : List (Input p))
    (hf : Forced t L (Visible p hist (codes w)) H qs)
    (hv : VectorBound t L w H qs)
    (ht : TrialBound (publicKey t L) (eval H (subject msg)) r v hist H qs)
    (hs : traceH H (verify (publicKey t L) msg σ) ⊆ qs)
    (ha : eval H (verify (publicKey t L) msg σ) = true) :
    emitted L w r v = some σ := by
  obtain ⟨a,y,htrial,hw,hr,hq⟩ := verify_success _ _ _ _ ha
  rw [hq] at hs
  let A := Visible p hist (codes w)
  have habove : (σ.above a y).holds (known L A) := by
    apply (σ.above a y).reverse t L A H _ hr visible_root
    apply hf.mono
    exact fun _ h => hs (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons_of_mem _ h))))
  have hi := (σ.wots_of_known a y habove).2
  have hi' : (w (leafIndex a)).map Prod.snd = some y := by
    rw [← codes_index]; exact hi
  have hvq : Input.encode t (leafIndex a) (recovered (publicKey t L) σ H a)
      σ.wcounter ∈ qs :=
    hs (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ List.mem_cons_self)))
  obtain ⟨hc,hc'⟩ := hv _ _ _ _ hvq hi' hw
  have hbelow : (σ.below a).holds (known L A) := by
    apply (σ.below a).reverse t L A H _ hc (visible_encoded _)
    apply hf.mono
    exact fun _ h => hs (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
  have hcov := σ.covered_of_known a hbelow
  obtain ⟨hsalt,hv'⟩ := ht _ _ _ (hs (List.mem_append_right _ List.mem_cons_self)) htrial hcov
  rw [← hsalt,hv']
  simpa [emitted,hc'] using (σ.signed_of_known a y hbelow habove).symm

/-- The same verification circuit accepts the honest fields whenever
the two searches succeeded under the same hash function. -/
theorem verify_emitted (t : DomainTag) (L : Labels p) (w : Encoding p)
    (r : Salt) (v : RouteSearch p) (H : Table p) (msg : Tx p) (σ : Signature p)
    (hp : Prescribed t L H)
    (hv : ∀ i, w i = Search.first (wotsAtHash H t i (L (encoded p i.val))))
    (ht : v = Search.first (trialAt H (publicKey t L) (eval H (subject msg)) r))
    (hs : emitted L w r v = some σ) :
    eval H (verify (publicKey t L) msg σ) = true := by
  cases v with
  | none => simp [emitted] at hs
  | some z =>
    obtain ⟨c,a⟩ := z
    cases hw : w (leafIndex a) with
    | none => simp [emitted,hw] at hs
    | some z' =>
      obtain ⟨j,y⟩ := z'
      have ht' := (Search.first_some.mp ht.symm).2
      have hw' := (Search.first_some.mp ((hv _).symm.trans hw)).2
      have he : σ = signFields L r c a j y := by simpa [emitted,hw] using hs.symm
      subst σ
      let sig := signFields L r c a j y
      have hb := (sig.below a).complete t L H hp (Signature.below_honest a y L r c j)
      have hu := (sig.above a y).complete t L H hp (Signature.above_honest a y L r c j)
      unfold trialAt publicKey at ht'
      unfold wotsAtHash at hw'
      simp only [verify,publicKey,eval_bind,checkSubject,eval_ask,Expansion.trial_view,
        signFields,ht',checkLower,Expansion.encode_view]
      change eval H (checkUpper _ sig a (decodeW p (H (.encode t (leafIndex a)
        (eval H ((sig.below a).run t)) j)).1)) = true
      erw [hb,hw',checkUpper,eval_map,hu]
      simp

end Graft
end
end
