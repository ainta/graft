module
public import Graft.Authenticate
public import Graft.Resolve
public import Graft.Scan

@[expose] public section

/-!
# Key generation and signing

The secret key consists of the seed and public key. This mathematical
specification uses the entire topologically ordered graph as a simple
recomputation strategy. It does not assume that a cache of hidden labels
is available. The transfer bound charges every such query. The cached
and on-demand implementations' costs are outside this specification.
-/

noncomputable section
namespace Graft

open Expansion Pos leanSphincs.Transfer
open scoped Classical

abbrev SecretKey (p : Profile) := Seed × PublicKey p

def keygen (p : Profile) [Layout p] (s : Seed) : Algo p (PublicKey p × SecretKey p) := do
  let t := domain.get (← ask (.derive s))
  let L ← Dag.labels p s t
  let pk := publicKey t L
  pure (pk,s,pk)

variable {p : Profile} [Layout p]

def routeSearch (pk : PublicKey p) (m : Subject p) (r : Salt) : Algo p (RouteSearch p) :=
  Search.run (fun c => (fun y => decode p ((trial p).get y)) <$> ask (.trial pk m r c))

def wordSearch (t : DomainTag) (i : LeafIndex p) (x : Label p) : Algo p (WordSearch p) :=
  Search.run (fun c => (fun y => decodeW p y.1) <$> ask (.encode t i x c))

def finish (s : Seed) (t : DomainTag) (r : Salt) (v : RouteSearch p) :
    Algo p (Option (Signature p)) :=
  match v with
  | none => pure none
  | some (c,a) => do
    let L ← Dag.labels p s t
    let w ← wordSearch t (leafIndex a) (L (encoded p (group p a)))
    pure (w.map (fun j => signFields L r c a j.1 j.2))

def sign (sk : SecretKey p) (msg : Tx p) : Algo p (Option (Signature p)) := do
  let m ← subject msg
  let r := salt.get (← ask (.salt sk.2.1 sk.1 m))
  let v ← routeSearch sk.2 m r
  finish sk.1 sk.2.1 r v

def Profile.keyCalls (p : Profile) := 1 + sites p
def Profile.signCalls (p : Profile) :=
  p.preCalls + (1 + (2^32 + (sites p + 2^32)))

attribute [local irreducible] Search.first Search.run

theorem keygen_bound (s : Seed) : Bounded (keygen p s) p.keyCalls := by
  unfold keygen Profile.keyCalls
  apply (bounded_ask _).bind
  intro x
  rw [bind_pure_comp]
  exact isWeightBound_map _ (Dag.labels_bound _ _)

theorem routeSearch_bound (pk : PublicKey p) (m : Subject p) (r : Salt) :
    Bounded (routeSearch pk m r) (2^32) :=
  Search.run_bound _ (fun _ => isWeightBound_map _ (bounded_ask _))

theorem wordSearch_bound (t : DomainTag) (i : LeafIndex p) (x : Label p) :
    Bounded (wordSearch t i x) (2^32) :=
  Search.run_bound _ (fun _ => isWeightBound_map _ (bounded_ask _))

theorem finish_bound (s : Seed) (t : DomainTag) (r : Salt) (v : RouteSearch p) :
    Bounded (finish s t r v) (sites p + 2^32) := by
  cases v with
  | none => exact bounded_pure _ _
  | some z =>
    obtain ⟨c,a⟩ := z
    rw [finish]
    apply (Dag.labels_bound _ _).bind
    intro L
    rw [bind_pure_comp]
    exact isWeightBound_map _ (wordSearch_bound _ _ _)

theorem sign_bound (sk : SecretKey p) (msg : Tx p) :
    Bounded (sign sk msg) p.signCalls :=
  (subject_bound msg).bind fun _ => (bounded_ask _).bind fun _ =>
    (routeSearch_bound _ _ _).bind fun _ => finish_bound _ _ _ _

variable (H : Table p)

def domainAt (s : Seed) := domain.get (H (.derive s))
def saltAt (s : Seed) (t : DomainTag) (m : Subject p) := salt.get (H (.salt t s m))

def encodingAt (t : DomainTag) (L : Labels p) : Encoding p :=
  fun i => Search.first (wotsAtHash H t i (L (encoded p i.val)))

theorem keygen_eval (s : Seed) (t : DomainTag) (L : Labels p) (ht : domainAt H s = t)
    (hr : Resolved s t H L) :
    eval H (keygen p s) = (publicKey t L,s,publicKey t L) := by
  unfold domainAt at ht
  simp only [keygen,eval_bind,eval_ask,derive_view,ht,Dag.labels_eval _ _ _ _ hr,eval_pure]

theorem routeSearch_eval (pk : PublicKey p) (m : Subject p) (r : Salt) :
    eval H (routeSearch pk m r) = Search.first (trialAt H pk m r) := by
  simp only [routeSearch,Search.run_eval,eval_map,eval_ask,trial_view]
  apply congrArg Search.first
  funext c
  rfl

theorem wordSearch_eval (t : DomainTag) (i : LeafIndex p) (x : Label p) :
    eval H (wordSearch t i x) = Search.first (wotsAtHash H t i x) := by
  simp only [wordSearch,Search.run_eval,eval_map,eval_ask,encode_view]
  apply congrArg Search.first
  funext c
  rfl

theorem emitted_some (L : Labels p) (w : Encoding p) (r : Salt) (c : Counter) (a : Challenge p) :
    emitted L w r (some (c,a)) =
      (w (leafIndex a)).map (fun j => signFields L r c a j.1 j.2) := by
  cases h : w (leafIndex a) <;> simp [emitted,h]

theorem finish_eval (s : Seed) (t : DomainTag) (L : Labels p) (r : Salt) (v : RouteSearch p)
    (hr : Resolved s t H L) :
    eval H (finish s t r v) = emitted L (encodingAt H t L) r v := by
  cases v with
  | none => simp [finish,emitted]
  | some z =>
    obtain ⟨c,a⟩ := z
    simp only [finish,eval_bind,Dag.labels_eval _ _ _ _ hr,wordSearch_eval,eval_pure]
    rw [emitted_some]
    rfl

theorem sign_eval (s : Seed) (pk : PublicKey p) (L : Labels p) (msg : Tx p)
    (hr : Resolved s pk.1 H L) :
    eval H (sign (s,pk) msg) =
      emitted L (encodingAt H pk.1 L) (saltAt H s pk.1 (eval H (subject msg)))
        (Search.first (trialAt H pk (eval H (subject msg)) (saltAt H s pk.1 (eval H (subject msg))))) := by
  simp only [sign,eval_bind,eval_ask,salt_view,routeSearch_eval,finish_eval _ _ _ _ _ _ hr,saltAt]

theorem correctness (s : Seed) (msg : Tx p) (σ : Signature p)
    (hs : eval H (sign (eval H (keygen p s)).2 msg) = some σ) :
    eval H (verify (eval H (keygen p s)).1 msg σ) = true := by
  let t := domainAt H s
  let L := eval H (Dag.labels p s t)
  have hr : Resolved s t H L := Dag.labels_resolved s t H
  rw [keygen_eval H s t L rfl hr] at hs ⊢
  change eval H (sign (s,publicKey t L) msg) = some σ at hs
  rw [sign_eval H s (publicKey t L) L msg hr] at hs
  let m := eval H (subject msg)
  let r := saltAt H s t m
  let v := Search.first (trialAt H (publicKey t L) m r)
  exact verify_emitted t L (encodingAt H t L) r v H msg σ hr.prescribed (fun _ => rfl) rfl hs

end Graft
end
end
