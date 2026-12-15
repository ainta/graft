module
public import Graft.FastPath
public import Graft.FastEval
public import Graft.FastChains
@[expose] public section
/-!
# A cached signer with the same observable behavior

A single evaluation covers every lower-tree sibling needed by the
opening. The WOTS message and each disclosed label agree with the
eager semantics for any fixed hash table and any seed and message.
-/
noncomputable section
namespace Graft.Fast
open Pos Expansion leanSphincs.Transfer
open scoped Classical

variable {p : Profile} [Layout p] (H : Table p)
variable (s : Seed) (t : DomainTag) (C : Cache p)

def emit (r : Salt) (c : Counter) (a : Challenge p) (A : Labels p)
    (v : WordSearch p) : Algo p (Option (Signature p)) :=
  match v with
  | none => pure none
  | some (j,w) => do
    let xs ← chains s t (leafIndex a) w
    let ys ← path s t C a
    pure (some ⟨r,c,j,fun l k => A (request p a l k),
      fun d => A (ownerPath p a d), fun d => A (bottomPath p a d),xs,ys⟩)

def completeRoute (r : Salt) (v : RouteSearch p) : Algo p (Option (Signature p)) :=
  match v with
  | none => pure none
  | some (c,a) => do
    let A ← build s t (leafIndex a)
    let v' ← wordSearch t (leafIndex a) (A (encoded p (group p a)))
    emit s t C r c a A v'

def sign (sk : Secret p) (msg : Tx p) : Algo p (Option (Signature p)) := do
  let m ← subject msg
  let r := salt.get (← ask (.salt sk.1.2.1 sk.1.1 m))
  let v ← routeSearch sk.1.2 m r
  completeRoute sk.1.1 sk.1.2.1 sk.2 r v

attribute [local irreducible] Search.first Search.run

variable (L : Labels p) (h : Resolved s t H L)
include h

theorem emit_eval (r : Salt) (c : Counter) (a : Challenge p) (v : WordSearch p) :
    eval H (emit s t (retain L) r c a (eval H (build s t (leafIndex a))) v) =
    v.map (fun j => signFields L r c a j.1 j.2) := by
  cases v with
  | none => rw [emit,eval_pure]; rfl
  | some z =>
    obtain ⟨j,w⟩ := z
    rw [emit,eval_bind,eval_bind,eval_pure,chains_eval H s t _ _ L h,path_eval H s t L h,
      Option.map_some]
    apply congrArg some
    apply Signature.ext
    · rfl
    · rfl
    · rfl
    · funext l k
      exact build_eval H s t (leafIndex a) L h (valid_request p a l k) (bucket_request a l k)
    · funext d
      apply build_eval H s t (leafIndex a) L h (valid_ownerPath p a d)
      rw [ownerPath,bucket_combined]
      rfl
    · funext d
      exact build_eval H s t (leafIndex a) L h (valid_bottomPath p a d) (bucket_bottomPath a d)
    · rfl
    · rfl

theorem completeRoute_eval (r : Salt) (v : RouteSearch p) :
    eval H (completeRoute s t (retain L) r v) =
    emitted L (encodingAt H t L) r v := by
  cases v with
  | none => simp [completeRoute,emitted]
  | some z =>
    obtain ⟨c,a⟩ := z
    have he : eval H (build s t (leafIndex a)) (encoded p (group p a)) =
        L (encoded p (group p a)) := by
      apply build_eval H s t (leafIndex a) L h (valid_encoded p (group_lt p a))
      rw [encoded,bucket_bottom,Nat.sub_self,pow_zero,Nat.div_one]; rfl
    rw [completeRoute,eval_bind,eval_bind,he,emit_eval H s t L h,emitted_some,wordSearch_eval]
    rfl

theorem sign_eval (msg : Tx p) :
    eval H (sign ((s,publicKey t L),retain L) msg) =
    eval H (Graft.sign (s,publicKey t L) msg) := by
  simp only [sign,Graft.sign,eval_bind]
  erw [completeRoute_eval H s t L h,finish_eval H s t L _ _ h]

omit h in
theorem agrees (msg : Tx p) :
    (eval H (generate p s)).1 = (eval H (keygen p s)).1 ∧
    eval H (sign (eval H (generate p s)).2 msg) =
    eval H (Graft.sign (eval H (keygen p s)).2 msg) := by
  let t := domainAt H s
  obtain ⟨A,hA⟩ := Dag.resolved_exists s t H
  rw [generate_eval H s t A rfl hA,keygen_eval H s t A rfl hA]
  exact ⟨rfl,sign_eval H s t A hA msg⟩

end Graft.Fast
end
end

