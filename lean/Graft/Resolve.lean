module
public import Graft.Dag

@[expose] public section

/-!
# Every hash table resolves all labels

One parallel evaluation of every vertex extends consistency through
one additional rank. The finite maximum rank therefore gives a fully
consistent assignment. The implemented topological pass returns that
assignment by the previously proved `labels_eval`.
-/

noncomputable section
namespace Graft.Dag
open Pos Expansion
open scoped Classical

variable {p : Profile} [Layout p]
variable (s : Seed) (t : DomainTag) (H : Table p)

theorem consistent_through (d : ℕ) :
    ∃ L : Labels p, (∀ x, ¬Valid p x → L x = 0) ∧
      ∀ v : Vertex p, rank p v.val < d → eval H (evaluate s t L v) = L v.val := by
  induction d with
  | zero => exact ⟨0,fun _ _ => rfl,fun _ h => False.elim ((Nat.not_lt_zero _) h)⟩
  | succ d ih =>
    obtain ⟨L,_,hl⟩ := ih
    let M : Labels p := fun x =>
      if h : Valid p x then eval H (evaluate s t L ⟨x,h⟩) else 0
    have hm (v : Vertex p) : M v.val = eval H (evaluate s t L v) := by
      unfold M
      rw [dite_eq_left v.property]
    refine ⟨M,fun x h => dite_eq_right h,?_⟩
    intro v hv
    rw [hm v]
    refine congrArg (eval H) (evaluate_congr s t M L v ?_)
    intro x hx
    let w : Vertex p := ⟨x,children_valid p v.property hx⟩
    exact (hm w).trans (hl w ((children_rank p v.property hx).trans_le
      (Nat.le_of_lt_succ hv)))

theorem resolved_exists : ∃ L : Labels p, Resolved s t H L := by
  let F : Vertex p → ℕ := fun v => rank p v.val
  obtain ⟨L,hout,h⟩ := consistent_through s t H (Finset.univ.sup F + 1)
  have he (v : Vertex p) := h v (Nat.lt_succ_of_le
    (Finset.le_sup (f := F) (Finset.mem_univ v)))
  refine ⟨L,?_,?_,hout⟩
  · intro x
    have hx := he ⟨x.val,x.2.1⟩
    unfold evaluate at hx
    rw [dite_eq_left x.2.2,eval_map,eval_ask,Origin.cell_view] at hx
    exact hx
  · intro x
    have hx := he ⟨x.val,x.2.1⟩
    unfold evaluate at hx
    rw [dite_eq_right x.2.2,eval_map,eval_ask,hash_view] at hx
    exact hx

theorem labels_resolved : Resolved s t H (eval H (labels p s t)) := by
  obtain ⟨L,h⟩ := resolved_exists s t H
  rw [labels_eval _ _ _ _ h]
  exact h

end Graft.Dag
end
end
