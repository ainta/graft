module
public import Graft.FastPlan
public import Graft.FastGuards
@[expose] public section

/-!
# Bottom-up signing evaluation

The sparse plan uses one hash for each non-source vertex. Inputs outside
the selected group do not participate. Correctness is pointwise in the
entire oracle table.
-/
noncomputable section
namespace Graft
open Pos Expansion leanSphincs.Transfer
open scoped Classical

def Profile.groupCalls (p : Profile) := 2^p.b * p.guardCalls + p.groupNodes
namespace Fast

variable {p : Profile} [Layout p]

def localPlan (p : Profile) (i : ℕ) :=
  (nodes p i).mergeSort (fun v w => decide (rank p w ≤ rank p v))

theorem local_order (p : Profile) (i : ℕ) :
    (localPlan p i).Pairwise (fun v w => rank p w ≤ rank p v) := by
  have key (a b c : Pos) : decide (rank p b ≤ rank p a) = true →
      decide (rank p c ≤ rank p b) = true → decide (rank p c ≤ rank p a) = true := by
    simp only [decide_eq_true_eq]
    exact fun h h' => h'.trans h
  have total (a b : Pos) :
      (decide (rank p b ≤ rank p a) || decide (rank p a ≤ rank p b)) = true := by
    simp [le_total]
  simpa only [localPlan,decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun v w : Pos => decide (rank p w ≤ rank p v))
      key total (nodes p i)

def active (p : Profile) (i : ℕ) (v : Pos) :=
  Valid p v ∧ ¬Raw p v ∧ bucket p v = some i

def complete (p : Profile) (i : ℕ) (vs : List Pos) : Prop :=
  ∀ v ∈ vs, ∀ w, active p i w → rank p w < rank p v → w ∈ vs

theorem complete_tail {i : ℕ} {v : Pos} {vs : List Pos}
    (hs : ∀ w ∈ vs, rank p w ≤ rank p v) (h : complete p i (v::vs)) : complete p i vs := by
  intro w hw u hu he
  rcases List.mem_cons.mp (h w (List.mem_cons_of_mem _ hw) u hu he) with rfl|hx
  · exact False.elim ((not_lt_of_ge (hs w hw)) he)
  · exact hx

theorem local_mem {i : ℕ} {v : Pos} (h : active p i v) : v ∈ localPlan p i :=
  List.mem_mergeSort.mpr (nodes_mem h.1 h.2.1 h.2.2)

theorem local_complete (p : Profile) [Layout p] (i : ℕ) :
    complete p i (localPlan p i) := fun _ _ _ hw _ => local_mem hw

variable (H : Table p) (s : Seed) (t : DomainTag) (i : LeafIndex p)
def fill (A : Labels p) : List Pos → Algo p (Labels p)
  | [] => pure A
  | v::vs => do
    let L ← fill A vs
    if hv : active p i.val v then
      let y ← Dag.evaluate s t L ⟨v,hv.1⟩
      pure (Function.update L v y)
    else pure L

def build : Algo p (Labels p) := do
  let A ← expand s t i
  fill s t i A (localPlan p i.val)

def matchesGroup (i : LeafIndex p) (vs : List Pos) (A L : Labels p) : Prop :=
  ∀ v, Valid p v → bucket p v = some i.val → (¬Raw p v → v ∈ vs) → A v = L v

theorem fill_eval (L : Labels p) (h : Resolved s t H L)
    (vs : List Pos) (ho : vs.Pairwise (fun v w => rank p w ≤ rank p v))
    (hc : complete p i.val vs) :
    matchesGroup i vs (eval H (fill s t i (eval H (expand s t i)) vs)) L := by
  induction vs with
  | nil =>
    intro v hv hb hr
    rw [fill,eval_pure]
    apply expand_eval H s t i L h hv _ hb
    exact by_contra fun hn => List.not_mem_nil (hr hn)
  | cons v vs ih =>
    obtain ⟨hord,hvs⟩ := List.pairwise_cons.mp ho
    have tail := ih hvs (complete_tail hord hc)
    intro w hw hb hm
    rw [fill,eval_bind]
    split
    · rename_i hv
      have labels : ∀ x ∈ children p v,
          eval H (fill s t i (eval H (expand s t i)) vs) x = L x := by
        intro x hx
        have hValid := children_valid p hv.1 hx
        have hBucket := bucket_child hv.1 hv.2.2 hx
        apply tail _ hValid hBucket
        intro hn
        have hr := children_rank p hv.1 hx
        rcases List.mem_cons.mp (hc v List.mem_cons_self x ⟨hValid,hn,hBucket⟩ hr) with he|he
        · rw [he] at hr
          exact False.elim (lt_irrefl _ hr)
        · exact he
      rw [eval_bind,eval_pure,Dag.evaluate_congr s t _ L ⟨v,hv.1⟩ labels,
        Dag.evaluate_resolved s t H L h]
      by_cases eq : w = v
      · subst w; exact Function.update_self _ _ _
      · rw [Function.update_of_ne eq]
        exact tail _ hw hb fun hn => (List.mem_cons.mp (hm hn)).resolve_left eq
    · rename_i hv
      rw [eval_pure]
      apply tail _ hw hb
      intro hn
      apply (List.mem_cons.mp (hm hn)).resolve_left
      intro eq
      subst w
      exact hv ⟨hw,hn,hb⟩

theorem build_eval (L : Labels p) (h : Resolved s t H L)
    {v : Pos} (hv : Valid p v) (hb : bucket p v = some i.val) : eval H (build s t i) v = L v := by
  rw [build,eval_bind]
  exact fill_eval H s t i L h _ (local_order _ _) (local_complete _ _) v hv hb
    (fun hn => local_mem ⟨hv,hn,hb⟩)

variable [ShortInputs p]
theorem small_children {v : Pos} (hv : active p i.val v) :
    (children p v).length ≤ 4 := by
  cases v with
  | guard _ _ _ _ _ _ => simp only [children]; split <;> simp
  | node x l o d y k =>
    simp only [children]
    split
    · simp
    · rw [List.length_append,guards,List.length_map]
      refine le_trans (Nat.add_le_add_left ?_ _)
        (ShortInputs.fan (p:=p) ⟨d,Nat.lt_succ_of_le hv.1.2.1⟩)
      simp only [descend]
      split
      · simp
      · split <;> simp
  | combine _ _ _ | lower _ _ => simp [children]
  | _ => have h := hv.2.2; simp [bucket] at h

theorem evaluate_charge (A : Labels p) {v : Pos} (hv : active p i.val v) :
    charge H (Dag.evaluate s t A ⟨v,hv.1⟩) = 1 := by
  rw [Dag.evaluate,dite_eq_right hv.2.1,charge_map,charge_ask]
  have h := overrun_block t (prescribed A ⟨v,hv.1,hv.2.1⟩)
  erw [Profile.extra_small p (small_children i hv)] at h
  have hp := Rpm.positive (Input.hash t (prescribed A ⟨v,hv.1,hv.2.1⟩))
  unfold overrun at h
  change Rpm.weight (Input.hash t (prescribed A ⟨v,hv.1,hv.2.1⟩)) = 1
  omega

theorem fill_charge (A : Labels p) (vs : List Pos) :
    charge H (fill s t i A vs) ≤ vs.length := by
  induction vs with
  | nil => simp [fill]
  | cons v vs ih =>
    rw [fill,charge_bind,List.length_cons]
    split
    · rename_i hv
      rw [charge_bind,evaluate_charge H s t i _ hv,charge_pure]
      omega
    · rw [charge_pure]
      omega

theorem build_charge : charge H (build s t i) ≤ p.groupCalls := by
  rw [build,charge_bind,expand_charge,Profile.groupCalls]
  apply Nat.add_le_add_left
  exact (fill_charge _ _ _ _ _ _).trans_eq (by rw [localPlan,List.length_mergeSort,nodes_length])

end Fast
end Graft
end
end

