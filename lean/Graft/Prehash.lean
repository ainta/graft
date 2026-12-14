module
public import Graft.Hits

@[expose] public section

/-!
# Subject collisions on the actual trace

For GP2, a prehash comes from a signing request or a public call. A
collision is charged only at the first appearance of its second input.
GP3 has no prehash. The comparison only needs injectivity of subjects
that occurred in the trace.
-/

noncomputable section
namespace Graft
open Expansion
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ}

def observed (P : Past p n) : List Message := P.filterMap Move.preimage

theorem observed_mono {Q P : Past p n} (h : Q <+: P) : observed Q ⊆ observed P := by
  obtain ⟨R,rfl⟩ := h
  rw [observed,observed,List.filterMap_append]
  exact List.subset_append_left _ _

theorem observed_at {x : Move p n} {P : Past p n} {m : Message}
    (hx : x ∈ P) (hm : x.preimage = some m) : m ∈ observed P :=
  List.mem_filterMap.mpr ⟨x,hx,hm⟩

theorem observed_call {P : Past p n} {m : Message} (hx : Input.pre m ∈ calls P) :
    m ∈ observed P := observed_at (call_mem.mp hx) rfl

theorem observed_request {P : Past p n} {u : Fin n} {m : Message} {h : ¬p.eth}
    (hx : Sum.inr (u,Tx.raw h m) ∈ P) : m ∈ observed P :=
  observed_at hx rfl

def Clash (H : Table p) (P : Past p n) (x : Move p n) : Prop :=
  ¬p.eth ∧ ∃ m, x.preimage = some m ∧ m ∉ observed P ∧
    ∃ y ∈ observed P, pre.get (H (.pre m)) = pre.get (H (.pre y))

def NoClash (H : Table p) (P : Past p n) : Prop :=
  Across P (fun Q x => ¬Clash H Q x)

theorem observed_unique (H : Table p) (P : Past p n) (he : ¬p.eth)
    (hc : NoClash H P) (x y : Message) (hx : x ∈ observed P) (hy : y ∈ observed P)
    (eq : pre.get (H (.pre x)) = pre.get (H (.pre y))) : x = y := by
  induction P using List.reverseRecOn with
  | nil => simp [observed] at hx
  | append_singleton P k ih =>
    have hp : NoClash H P := fun Q z hz => hc _ _ (hz.trans (List.prefix_append _ _))
    have hn := hc P k List.prefix_rfl
    have prev (m : Message) (hm : m ∈ observed (P ++ [k])) (h : m ∉ observed P) :
        k.preimage = some m := by
      rw [observed,List.filterMap_append,List.mem_append] at hm
      obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp (hm.resolve_left h)
      rwa [List.mem_singleton.mp hz] at he
    by_cases h₁ : x ∈ observed P
    · by_cases h₂ : y ∈ observed P
      · exact ih hp h₁ h₂
      · exact False.elim (hn ⟨he,y,prev y hy h₂,h₂,x,h₁,eq.symm⟩)
    · by_cases h₂ : y ∈ observed P
      · exact False.elim (hn ⟨he,x,prev x hx h₁,h₁,y,h₂,eq⟩)
      · exact Option.some.inj ((prev x hx h₁).symm.trans (prev y hy h₂))

theorem subject_unique (H : Table p) (P : Past p n) (hc : NoClash H P)
    (msg old : Tx p) (u : Fin n) (hmsg : traceH H (subject msg) ⊆ calls P)
    (hold : Sum.inr (u,old) ∈ P) (he : eval H (subject msg) = eval H (subject old)) :
    msg = old := by
  cases msg with
  | fixed h m => exact subject_eth h H he
  | raw h m =>
    cases old with
    | fixed => contradiction
    | raw _ y =>
      simp only [subject,traceH_map,traceH_ask] at hmsg
      simp only [subject,eval_map,eval_ask,pre_view] at he
      exact congrArg (Tx.raw h) (observed_unique H P h hc m y
        (observed_call (hmsg List.mem_cons_self)) (observed_request hold)
        ((preEquiv h).injective he))

theorem subject_trace_eq (H H' : Table p) (m : Tx p) :
    traceH H (subject m) = traceH H' (subject m) := by
  cases m <;> simp [subject,traceH_map]

theorem book_congr {H H' : Table p} (u : Fin n) (P : Past p n)
    (h : ∀ msg, Sum.inr (u,msg) ∈ P → eval H' (subject msg) = eval H (subject msg)) :
    book H' P u = book H P u := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P x ih =>
    rw [book_append,book_append,ih (fun m hm => h m (List.mem_append_left _ hm))]
    cases x with
    | inl => rfl
    | inr r =>
      obtain ⟨v,msg⟩ := r
      by_cases he : u = v
      · subst v
        rw [Move.add,Move.add,h msg (List.mem_append_right _ List.mem_cons_self)]
      · simp [Move.add,he]

theorem assignment_congr {H H' : Table p} (P : Past p n)
    (h : ∀ m, eval H' (subject m) = eval H (subject m)) :
    assignment H' P = assignment H P := by
  funext u j
  rw [assignment,assignment,book_congr u P (fun m _ => h m)]

end Graft
end
end
