module
public import Graft.FastGroup
@[expose] public section

/-!
# A finite evaluation plan for each signing group

List lengths are computed using small sums of per-depth counts, without
unfolding every vertex in a concrete signing graph.
-/
noncomputable section
namespace Graft
open Pos
open scoped Classical
def Profile.unitNodes (p : Profile) :=
  ((List.range p.g).map fun k => 2^(p.depth k) * (p.guard k)).sum +
  ((List.range (p.L+1)).map fun d => 2^d * (p.edge d+1)).sum

def Profile.graphNodes (p : Profile) :=
  ((List.range p.r).map fun l => p.owners l * p.unitNodes).sum +
  ((List.range p.u).map fun d => 2^(p.u-(d+1))).sum

def Profile.groupNodes (p : Profile) :=
  2^p.b * p.graphNodes + ((List.range p.b).map fun d => 2^(p.b-(d+1))).sum

namespace Fast
variable {p : Profile} [Layout p]

def over (n : ℕ) (f : ℕ → List Pos) := (List.range n).flatMap f

theorem over_mem {v : Pos} {n j : ℕ} {f : ℕ → List Pos} (hj : j < n)
    (h : v ∈ f j) : v ∈ over n f :=
  List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,h⟩

theorem over_length (n : ℕ) (f : ℕ → List Pos) (g : ℕ → ℕ)
    (h : ∀ j, (f j).length = g j) :
    (over n f).length = ((List.range n).map g).sum := by
  unfold over
  rw [List.length_flatMap]
  congr 1
  exact List.map_congr_left fun j _ => h j

theorem over_const (n k : ℕ) (f : ℕ → List Pos)
    (h : ∀ j, (f j).length = k) : (over n f).length = n*k := by
  rw [over_length n f (fun _ => k) h]
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Nat.succ_mul]

def treePlan (p : Profile) (x l o : ℕ) : List Pos :=
  (over p.g fun k => over (2^p.depth k) fun t =>
    (List.range (p.guard k)).map fun z => .guard x l o k t z) ++
  (over (p.L+1) fun d => over (2^d) fun t =>
    (List.range (p.edge d+1)).map fun z => .node x l o d t z)

def graphPlan (p : Profile) (x : ℕ) : List Pos :=
  (over p.r fun l => over (p.owners l) fun o => treePlan p x l o) ++
  (over p.u fun d => (List.range (2^(p.u-(d+1)))).map fun t => .combine x (d+1) t)

def nodes (p : Profile) (i : ℕ) : List Pos :=
  (over (2^p.b) fun j => graphPlan p (i*2^p.b+j)) ++
  (over p.b fun d => (List.range (2^(p.b-(d+1)))).map fun j =>
    .lower (d+1) (i*2^(p.b-(d+1))+j))

theorem tree_length (x l o : ℕ) : (treePlan p x l o).length = p.unitNodes := by
  rw [treePlan,List.length_append,Profile.unitNodes]
  congr 1 <;> apply over_length <;> intro k <;> apply over_const <;> intro t <;> simp

theorem graph_length (x : ℕ) : (graphPlan p x).length = p.graphNodes := by
  rw [graphPlan,List.length_append,Profile.graphNodes]
  congr 1
  · apply over_length
    intro l
    exact over_const _ _ _ (tree_length x l)
  · apply over_length
    intro d
    simp

theorem nodes_length (i : ℕ) : (nodes p i).length = p.groupNodes := by
  rw [nodes,List.length_append,Profile.groupNodes]
  congr 1
  · exact over_const _ _ _ fun _ => graph_length _
  · apply over_length
    intro d
    simp

theorem reindex {x i b : ℕ} (h : x/2^b = i) :
    i*2^b+(x%2^b) = x := by
  rw [← h,mul_comm]
  exact Nat.div_add_mod _ _

theorem graph_in {i x : ℕ} {v : Pos} (hb : x/2^p.b = i)
    (hv : v ∈ graphPlan p x) : v ∈ nodes p i := by
  apply List.mem_append_left
  apply over_mem (Nat.mod_lt x (show 0 < 2^p.b by positivity))
  rw [reindex hb]
  exact hv

theorem nodes_mem {i : ℕ} {v : Pos} (hv : Valid p v) (hr : ¬ Raw p v)
    (hb : bucket p v = some i) : v ∈ nodes p i := by
  cases v with
  | guard x l o k t z =>
    refine graph_in (x:=x) (Option.some.inj hb) ?_
    apply List.mem_append_left
    refine over_mem hv.1.2.1 (over_mem hv.1.2.2 ?_)
    apply List.mem_append_left
    refine over_mem hv.2.1 (over_mem hv.2.2.1 ?_)
    exact List.mem_map.mpr ⟨z,List.mem_range.mpr (lt_of_le_of_ne hv.2.2.2 hr),rfl⟩
  | node x l o d t z =>
    refine graph_in (x:=x) (Option.some.inj hb) ?_
    apply List.mem_append_left
    refine over_mem hv.1.2.1 (over_mem hv.1.2.2 ?_)
    apply List.mem_append_right
    refine over_mem (Nat.lt_succ_of_le hv.2.1) (over_mem hv.2.2.1 ?_)
    exact List.mem_map.mpr ⟨z,List.mem_range.mpr (Nat.lt_succ_of_le hv.2.2.2),rfl⟩
  | combine x d t =>
    cases d with
    | zero => exact (Nat.lt_irrefl _ hv.2.1).elim
    | succ d =>
      refine graph_in (x:=x) (Option.some.inj hb) ?_
      apply List.mem_append_right
      apply over_mem (Nat.lt_of_succ_le hv.2.2.1)
      exact List.mem_map.mpr ⟨t,List.mem_range.mpr hv.2.2.2,rfl⟩
  | lower d x =>
    cases d with
    | zero => exact (Nat.lt_irrefl _ hv.1).elim
    | succ d =>
      apply List.mem_append_right
      apply over_mem (Nat.lt_of_succ_le hv.2.1)
      refine List.mem_map.mpr ⟨x%2^(p.b-(d+1)),List.mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
      rw [reindex (x:=x) (Option.some.inj hb)]
  | _ => simp [bucket] at hb

end Fast
end Graft
end
end

