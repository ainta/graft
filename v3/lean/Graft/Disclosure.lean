module
public import Graft.Visibility

@[expose] public section

/-!
# Visible openings imply coverage and one-time binding

The full-depth guard forces an actual visit to the slot, even when its
digit is zero. On a sibling chain the other signature either follows
that sibling or gives at least the required number of remaining steps.
These are exactly the coverage tests used by the counting argument.

The one-time chains are reused only with the same encoded child. Their
constant digit sum upgrades componentwise bounds to equality.
-/

namespace Graft
open leanSphincs.MultiUser.Cover
open scoped Classical

namespace Pos

variable {p : Profile} {H : History p} {w : Codes p}
  {a : Challenge p} {l : Fin p.r}

theorem opened_mem {b : Challenge p} (h : b ∈ H) (hi : b.1.val = a.1.val) :
    b.2 ∈ openedAt H a.1 := by
  exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨h,decide_eq_true (Fin.ext hi)⟩,rfl⟩

theorem guard_witness {k : ℕ} (hv : Visible p H w (guardAt p a l k)) :
    ∃ s ∈ openedAt H a.1, owner p s l = owner p a.2 l ∧
      slotPrefix p (s.2 l).1 (p.depth k) = slotPrefix p (a.2.2 l).1 (p.depth k) ∧
      digit p (a.2.2 l) (p.L+k) ≤ digit p (s.2 l) (p.L+k) := by
  simp only [guardAt,Visible] at hv
  obtain ⟨b,hb,hi,ho,hs⟩ := seen_at hv
  exact ⟨b.2,opened_mem hb hi,ho,hs⟩

theorem edge_witness {d : ℕ} (hd : d < p.L)
    (hv : Visible p H w (edgeAt p a l d)) :
    ∃ s ∈ openedAt H a.1, owner p s l = owner p a.2 l ∧
      slotPrefix p (s.2 l).1 d = slotPrefix p (a.2.2 l).1 d ∧
      (slotPrefix p (s.2 l).1 (d+1) ≠ slotPrefix p (a.2.2 l).1 (d+1) ∨
       digit p (a.2.2 l) d ≤ digit p (s.2 l) d) := by
  simp only [edgeAt,Visible,Nat.succ_ne_zero,false_or,Nat.add_sub_cancel,sibling_div,
    prefix_parent p _ hd] at hv
  obtain ⟨b,hb,hi,ho,hs,hz⟩ := seen_at hv
  refine ⟨b.2,opened_mem hb hi,ho,hs,?_⟩
  rcases hz with e|h
  · exact Or.inl (fun eq => sibling_ne _ (e.symm.trans eq))
  · exact Or.inr h

theorem supply_witness {k : Coord p} (hv : Visible p H w (request p a l k)) :
    ∃ s ∈ openedAt H a.1, owner p s l = owner p a.2 l ∧
      Supplies p (s.2 l) (a.2.2 l) k := by
  by_cases hd : k.val < p.L
  · rw [request,ite_eq_left hd] at hv
    obtain ⟨s,hs,ho,hx,hz⟩ := edge_witness hd hv
    refine ⟨s,hs,ho,?_⟩
    simp only [Supplies,dite_eq_left hd]
    exact ⟨hx,by simpa only [digit_fin,Fin.le_def] using hz⟩
  · rw [request,ite_eq_right hd] at hv
    obtain ⟨s,hs,ho,hx,hz⟩ := guard_witness hv
    refine ⟨s,hs,ho,?_⟩
    have hk : k.val-p.L < p.g := by have := k.isLt; omega
    rw [Nat.add_sub_of_le (le_of_not_gt hd), digit_fin, digit_fin] at hz
    simp only [Profile.depth,dite_eq_left hk] at hx
    simp only [Supplies,dite_eq_right hd]
    exact ⟨hx,hz⟩

/-- This is the bridge from the labelled hash graph to the exact predicate
whose covered fraction enters the multi-user probability analysis. -/
theorem covered_of_visible [Layout p]
    (hv : ∀ l k, Visible p H w (request p a l k)) : Covered p H a := by
  intro j
  refine ⟨?_,fun k => supply_witness (hv j k)⟩
  obtain ⟨k,hk⟩ := Layout.terminal (p := p)
  let i : Coord p := ⟨p.L+k.val, Nat.add_lt_add_left k.isLt _⟩
  have hi : ¬i.val < p.L := by simp [i]
  have h : Visible p H w (guardAt p a j k.val) := by
    simpa only [request,ite_eq_right hi,i,Nat.add_sub_cancel_left] using hv j i
  obtain ⟨s,hs,ho,hx,_⟩ := guard_witness h
  rw [Profile.depth_fin,hk,prefix_last,prefix_last] at hx
  exact ⟨s,hs,ho,Fin.ext hx⟩

theorem wots_positive [Layout p] (v : WotsWord p) : ∃ k, 0 < (v.val k).val := by
  by_contra bad
  have hzero (k : Fin p.z) : (v.val k).val = 0 :=
    Nat.eq_zero_of_not_pos (fun h => bad ⟨k,h⟩)
  have ht := v.property
  simp only [hzero,Finset.sum_const_zero] at ht
  exact (Nat.ne_of_gt (Layout.nonzero (p := p))) ht.symm

theorem wots_antichain (u v : WotsWord p) (le : ∀ k, (u.val k).val ≤ (v.val k).val) :
    u = v := by
  apply Subtype.ext
  funext k
  apply Fin.ext
  by_contra ne
  have h := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun i => (u.val i).val) (g := fun i => (v.val i).val)
    (fun j _ => le j) ⟨k,Finset.mem_univ k,lt_of_le_of_ne (le k) ne⟩
  rw [u.property,v.property] at h
  exact lt_irrefl _ h

/-- Opening an entire one-time signature makes the original successful
vector and at least one signing request for the same group necessary. -/
theorem wots_of_visible [Layout p] {i : ℕ} {v : WotsWord p}
    (hv : ∀ k, Visible p H w (wotsAt p i v k)) :
    (∃ a ∈ H, group p a = i) ∧ w i = some v := by
  obtain ⟨k,hk⟩ := wots_positive v
  obtain ⟨a,ha,hi,u,hu,_⟩ := Or.resolve_left (hv k) (Nat.ne_of_gt hk)
  refine ⟨⟨a,ha,hi⟩,hu.trans (congrArg some (wots_antichain v u ?_).symm)⟩
  intro j
  rcases hv j with h|⟨b,hb,hj,v',hv',hz⟩
  · rw [h]; exact Nat.zero_le _
  · obtain rfl := Option.some.inj (hu.symm.trans hv')
    rw [wd_fin] at hz
    exact hz

end Pos
end Graft
end
