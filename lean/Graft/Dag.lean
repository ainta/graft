module
public import Graft.Sources

@[expose] public section

/-!
# Computing the honest labels

A topological evaluation reads raw chunks and hashes ordered child
lists. Its work is bounded by the size of the finite graph. Repeated
reads of a shared expansion are identical under a fixed oracle.
-/

noncomputable section
namespace Graft
open Pos Expansion leanSphincs.Transfer
open scoped Classical

variable {p : Profile} [Layout p]

structure Resolved (s : Seed) (t : DomainTag) (H : Table p) (L : Labels p) : Prop where
  source : ∀ v : Origin p,
    (Origin.cell v).get (H (Batch.query s t (Origin.locate v).1)) = L v.val
  prescribed : Prescribed t L H
  outside : ∀ v, ¬Valid p v → L v = 0

namespace Dag

variable (p) in
def schedule : List (Vertex p) :=
  (Finset.univ : Finset (Vertex p)).toList.mergeSort
    (fun v w => decide (rank p w.val ≤ rank p v.val))

theorem ordered :
    (schedule p).Pairwise (fun v w => rank p w.val ≤ rank p v.val) := by
  unfold schedule
  have key (a b c : Vertex p) : decide (rank p b.val ≤ rank p a.val) = true →
      decide (rank p c.val ≤ rank p b.val) = true →
      decide (rank p c.val ≤ rank p a.val) = true := by
    simp only [decide_eq_true_eq]
    exact fun h h' => h'.trans h
  have total (a b : Vertex p) :
      (decide (rank p b.val ≤ rank p a.val) || decide (rank p a.val ≤ rank p b.val)) = true := by
    simp [le_total]
  simpa only [decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun v w : Vertex p =>
      decide (rank p w.val ≤ rank p v.val)) key total (Finset.univ : Finset (Vertex p)).toList

@[simp] theorem schedule_mem (v : Vertex p) : v ∈ schedule p := by simp [schedule]

theorem schedule_length : (schedule p).length ≤ sites p := by
  rw [schedule,List.length_mergeSort,Finset.length_toList,Finset.card_univ]
  exact sites_bound p

def evaluate (s : Seed) (t : DomainTag) (L : Labels p) (v : Vertex p) : Algo p (Label p) :=
  if h : Raw p v.val then
    let z : Origin p := ⟨v.val,v.property,h⟩
    (Origin.cell z).get <$> ask (Batch.query s t (Origin.locate z).1)
  else (digest p).get <$> ask (.hash t (prescribed L ⟨v.val,v.property,h⟩))

theorem evaluate_bound (s : Seed) (t : DomainTag) (L : Labels p) (v : Vertex p) :
    Bounded (evaluate s t L v) 1 := by
  unfold evaluate
  split <;> exact isWeightBound_map _ (bounded_ask _)

theorem prescribed_congr (L M : Labels p) (z : Site p)
    (h : ∀ x ∈ children p z.val, L x = M x) : prescribed L z = prescribed M z := by
  refine Block.ext ?_ ?_
  · rfl
  rw [Block.values_prescribed,Block.values_prescribed]
  exact List.map_congr_left h

theorem evaluate_congr (s : Seed) (t : DomainTag) (L M : Labels p) (v : Vertex p)
    (h : ∀ x ∈ children p v.val, L x = M x) : evaluate s t L v = evaluate s t M v := by
  unfold evaluate
  split
  · rfl
  · rename_i h'
    rw [prescribed_congr L M ⟨v.val,v.property,h'⟩ h]

theorem evaluate_resolved (s : Seed) (t : DomainTag) (H : Table p) (L : Labels p)
    (hr : Resolved s t H L) (v : Vertex p) : eval H (evaluate s t L v) = L v.val := by
  unfold evaluate
  split
  · rename_i h
    rw [eval_map,eval_ask,Origin.cell_view]
    exact hr.source ⟨v.val,v.property,h⟩
  · rename_i h
    rw [eval_map,eval_ask,hash_view]
    exact hr.prescribed ⟨v.val,v.property,h⟩

def run (s : Seed) (t : DomainTag) : List (Vertex p) → Algo p (Labels p)
  | [] => pure 0
  | v::vs => do
    let L ← run s t vs
    let y ← evaluate s t L v
    pure (Function.update L v.val y)

theorem run_bound (s : Seed) (t : DomainTag) (vs : List (Vertex p)) :
    Bounded (run s t vs) vs.length := by
  induction vs with
  | nil => exact bounded_pure _ _
  | cons v vs ih =>
    rw [run,List.length_cons]
    apply ih.bind
    intro L
    rw [bind_pure_comp]
    exact isWeightBound_map _ (evaluate_bound _ _ _ _)

def Down (vs : List (Vertex p)) : Prop :=
  ∀ v ∈ vs, ∀ w : Vertex p, rank p w.val < rank p v.val → w ∈ vs

theorem tail_down {v : Vertex p} {vs : List (Vertex p)}
    (hs : ∀ w ∈ vs, rank p w.val ≤ rank p v.val) (hd : Down (v::vs)) : Down vs := by
  intro w hw u hu
  rcases List.mem_cons.mp (hd w (List.mem_cons_of_mem _ hw) u hu) with rfl|hx
  · exact False.elim ((not_lt_of_ge (hs w hw)) hu)
  · exact hx

theorem run_resolved (s : Seed) (t : DomainTag) (H : Table p) (L : Labels p)
    (hr : Resolved s t H L) (vs : List (Vertex p))
    (hs : vs.Pairwise (fun v w => rank p w.val ≤ rank p v.val)) (hd : Down vs) :
    ∀ v ∈ vs, eval H (run s t vs) v.val = L v.val := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨hv,hs⟩ := List.pairwise_cons.mp hs
    have hi := ih hs (tail_down hv hd)
    have hmatch : ∀ x ∈ children p v.val, eval H (run s t vs) x = L x := by
      intro x hx
      let u : Vertex p := ⟨x,children_valid p v.property hx⟩
      have hu : rank p u.val < rank p v.val := children_rank p v.property hx
      apply hi u
      rcases List.mem_cons.mp (hd v List.mem_cons_self u hu) with he|he
      · rw [he] at hu
        exact False.elim (lt_irrefl _ hu)
      · exact he
    rw [run,eval_bind,eval_bind,eval_pure,evaluate_congr s t _ L v hmatch,
      evaluate_resolved s t H L hr]
    intro w hw
    by_cases he : w = v
    · subst w
      rw [Function.update_self]
    · rw [Function.update_of_ne (show w.val ≠ v.val from fun eq => he (Subtype.ext eq))]
      exact hi w ((List.mem_cons.mp hw).resolve_left he)

theorem run_outside (s : Seed) (t : DomainTag) (H : Table p) (vs : List (Vertex p))
    (x : Pos) (hx : ¬Valid p x) : eval H (run s t vs) x = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have he : x ≠ v.val := fun eq => hx (eq.symm ▸ v.property)
    rw [run,eval_bind,eval_bind,eval_pure,Function.update_of_ne he,ih]

def labels (p : Profile) [Layout p] (s : Seed) (t : DomainTag) : Algo p (Labels p) :=
  run s t (schedule p)

theorem labels_bound (s : Seed) (t : DomainTag) : Bounded (labels p s t) (sites p) :=
  (run_bound s t _).mono schedule_length

theorem labels_eval (s : Seed) (t : DomainTag) (H : Table p) (L : Labels p)
    (hr : Resolved s t H L) : eval H (labels p s t) = L := by
  funext x
  by_cases hx : Valid p x
  · exact run_resolved s t H L hr _ ordered (fun _ _ _ _ => schedule_mem _)
      ⟨x,hx⟩ (schedule_mem _)
  · exact (run_outside s t H _ x hx).trans (hr.outside x hx).symm

end Dag
end Graft
end
end
