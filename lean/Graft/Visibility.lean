module
public import Graft.Paths

@[expose] public section

/-!
# Which private chain points become available?

The visibility invariant is a function of positions and the opening history.
It does not inspect the corresponding labels. We give away all owner roots
and external Merkle labels. The invariant is closed under public evaluation,
even for the shared successor of several owners.
-/

namespace Graft
namespace Pos
open scoped Classical

variable (p : Profile)

abbrev History := List (Challenge p)
abbrev Codes := ℕ → Option (WotsWord p)

/-- A previous visit to the named graph, layer and owner. -/
def Seen (H : History p) (i l o : ℕ) (test : Entry p → Prop) : Prop :=
  ∃ a ∈ H, a.1.val = i ∧ ∃ j : Fin p.r, j.val = l ∧ owner p a.2 j = o ∧ test (a.2.2 j)

def Visible (H : History p) (w : Codes p) : Pos → Prop
  | .guard i l o k x z => Seen p H i l o fun t =>
      slotPrefix p t.1 (p.depth k) = x ∧ z ≤ digit p t (p.L+k)
  | .node i l o d x z => d = 0 ∨ Seen p H i l o fun t =>
      slotPrefix p t.1 (d-1) = x/2 ∧ (slotPrefix p t.1 d = x ∨ z ≤ digit p t (d-1))
  | .chain i k z => z = 0 ∨
      ∃ a ∈ H, group p a = i ∧ ∃ v, w i = some v ∧ z ≤ wd p v k
  | _ => True

variable {p} {H H' : History p} {w : Codes p} {v : Pos}

theorem Seen.weaken {i l o : ℕ} {s t : Entry p → Prop} (hs : Seen p H i l o s)
    (hh : H ⊆ H') (imp : ∀ a, s a → t a) : Seen p H' i l o t := by
  obtain ⟨a,ha,hi,j,hj,ho,he⟩ := hs
  exact ⟨a,hh ha,hi,j,hj,ho,imp _ he⟩

theorem Visible.mono (h : Visible p H w v) (hh : H ⊆ H') : Visible p H' w v := by
  cases v with
  | guard => simp only [Visible] at h ⊢; exact h.weaken hh (fun _ => id)
  | node => exact Or.imp_right (fun hs => Seen.weaken hs hh (fun _ => id)) h
  | chain =>
    apply Or.imp_right _ h
    rintro ⟨a,ha,hx⟩
    exact ⟨a,hh ha,hx⟩
  | _ => trivial

theorem visible_start (i l o : ℕ) : Visible p H w (start i l o) := Or.inl rfl

theorem visible_combined (i h x : ℕ) : Visible p H w (combined i h x) := by
  unfold combined
  split
  · exact visible_start _ _ _
  · trivial

theorem visible_graph (i : ℕ) : Visible p H w (graph p i) := visible_combined _ _ _

theorem visible_bottom (h x : ℕ) : Visible p H w (bottom p h x) := by
  unfold bottom
  split
  · exact visible_graph _
  · trivial

theorem visible_encoded (i : ℕ) : Visible p H w (encoded p i) := visible_bottom _ _

theorem visible_top (h x : ℕ) : Visible p H w (top h x) := by
  unfold top; split <;> trivial

theorem visible_root : Visible p H w (root p) := visible_top _ _

theorem visible_guard {a : Challenge p} (ha : a ∈ H) (l : Fin p.r) (k : ℕ) :
    Visible p H w (guardAt p a l k) :=
  ⟨a,ha,rfl,l,rfl,rfl,rfl,le_rfl⟩

theorem visible_edge {a : Challenge p} (ha : a ∈ H) (l : Fin p.r) {d : ℕ} (hd : d < p.L) :
    Visible p H w (edgeAt p a l d) := by
  refine Or.inr ⟨a,ha,rfl,l,rfl,rfl,?_,Or.inr le_rfl⟩
  rw [sibling_div,prefix_parent p _ hd]
  rfl

theorem visible_request {a : Challenge p} (ha : a ∈ H) (l : Fin p.r) (k : Coord p) :
    Visible p H w (request p a l k) := by
  unfold request
  split
  · exact visible_edge ha _ (by assumption)
  · exact visible_guard ha _ _

theorem visible_wots {a : Challenge p} (ha : a ∈ H) {v : WotsWord p}
    (hw : w (group p a) = some v) (k : Fin p.z) :
    Visible p H w (wotsAt p (group p a) v k) :=
  Or.inr ⟨a,ha,rfl,v,hw,by rw [wd_fin]⟩

/-- Visiting the child itself makes every outgoing point available. -/
theorem visible_visited {i l o d x z : ℕ} (hd : d ≤ p.L)
    (vis : Seen p H i l o (fun t => slotPrefix p t.1 d = x)) :
    Visible p H w (.node i l o d x z) := by
  by_cases hz : d = 0
  · exact Or.inl hz
  · refine Or.inr (vis.weaken (by exact fun _ h => h) ?_)
    intro t ht
    exact ⟨by rw [prefix_down p _ (by omega) hd,ht],Or.inl ht⟩

theorem visible_merge [Layout p] {i l o d x z : ℕ} (hd : d ≤ p.L)
    (sons : ∀ u ∈ guards p i l o d x ++ descend p i l o d x, Visible p H w u) :
    Visible p H w (.node i l o d x z) := by
  apply visible_visited hd
  by_cases h : d < p.L
  · have left := sons (.node i l o (d+1) (x*2) 0)
      (List.mem_append_right _ (by simp [descend,h]))
    have seen := Or.resolve_left left (Nat.succ_ne_zero d)
    apply Seen.weaken seen (by exact fun _ h => h)
    intro t ht
    simpa using ht.1
  · obtain ⟨k,hk⟩ := Layout.terminal (p := p)
    have hd' : p.depth k.val = d := by rw [Profile.depth_fin,hk]; omega
    have leaf := sons (.guard i l o k.val x 0) (List.mem_append_left _
      ((guards_mem p).mpr ⟨k.val,k.isLt,hd',rfl⟩))
    simp only [Visible] at leaf
    apply Seen.weaken leaf (by exact fun _ h => h)
    intro t ht
    simpa only [hd'] using ht.1

/-- Every public evaluation stays inside the visibility invariant. -/
theorem visible_closed [Layout p] (hv : Valid p v) (derived : ¬Raw p v)
    (sons : ∀ u ∈ children p v, Visible p H w u) : Visible p H w v := by
  cases v with
  | guard i l o k x z =>
    have hl := lt_of_le_of_ne hv.2.2.2 derived
    have prev := sons (.guard i l o k x (z+1)) (by simp [children,hl])
    simp only [Visible] at prev ⊢
    exact Seen.weaken prev (by exact fun _ h => h) (fun _ h => ⟨h.1,(Nat.le_succ _).trans h.2⟩)
  | node i l o d x z =>
    by_cases hl : z < p.edge d
    · have prev := sons (.node i l o d x (z+1)) (by simp [children,hl])
      rcases prev with h|hs
      · exact Or.inl h
      · exact Or.inr (Seen.weaken hs (by exact fun _ h => h)
          (fun _ h => ⟨h.1,h.2.imp_right (fun hg => (Nat.le_succ _).trans hg)⟩))
    · simp only [children,ite_eq_right hl] at sons
      exact visible_merge hv.2.1 sons
  | chain i k z =>
    have hl := lt_of_le_of_ne hv.2.2 derived
    have prev := sons (.chain i k (z+1)) (by simp [children,hl])
    obtain ⟨a,ha,hi,w',hw,hz⟩ := Or.resolve_left prev (Nat.succ_ne_zero z)
    exact Or.inr ⟨a,ha,hi,w',hw,(Nat.le_succ _).trans hz⟩
  | _ => trivial

theorem seen_at {i : ℕ} {l : Fin p.r} {o : ℕ} {test : Entry p → Prop}
    (seen : Seen p H i l.val o test) :
    ∃ a ∈ H, a.1.val = i ∧ owner p a.2 l = o ∧ test (a.2.2 l) := by
  obtain ⟨a,ha,hi,j,hj,ho,ht⟩ := seen
  obtain rfl := Fin.ext hj
  exact ⟨a,ha,hi,ho,ht⟩

end Pos
end Graft
end
