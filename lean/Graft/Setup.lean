module
public import Graft.Estimate

@[expose] public section

/-!
# Coincidences between users

For different users a shared public prefix costs 2⁻¹³⁶. Conditional on
that equality, the label at any fixed position is still independent,
as is the entire one-time search at any fixed leaf. Its first accepted
vector, when present, has at most the mass of a uniform vector.
-/

noncomputable section
namespace Graft
open Vault leanSphincs.MultiUser.Cover ENNReal
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ}

namespace Setup

variable (p) (u v : Fin n)

theorem seed (hne : v ≠ u) :
    prob (fun w : World p n => w.seeds u = w.seeds v) ≤ unitRate 256 := by
  apply prob_resample _ (World.seedCell u)
  intro w
  simp only [World.seed_read,World.seed_else _ _ hne]
  exact (avg_point (w.seeds v)).le

theorem tag_pair (hne : v ≠ u) :
    prob (fun w : World p n => tag w.K u = tag w.K v) ≤ unitRate 136 := by
  apply prob_resample _ (World.tagCell u)
  intro w
  simp only [World.tag_read,World.tag_else _ _ hne]
  exact (avg_point (tag w.K v)).le

def sameLabel (x : Vertex p) (w : World p n) :=
  tag w.K u = tag w.K v ∧ labels w.K u x.val = labels w.K v x.val

theorem label_pair (hne : v ≠ u) (x : Vertex p) :
    prob (sameLabel p u v x) ≤ unitRate 136 * unitRate p.bits := by
  unfold sameLabel
  apply le_trans _ (mul_le_mul' (tag_pair p u v hne) le_rfl)
  apply prob_fixed _ _ (World.labelCell u x)
  · intro w he y
    rw [World.label_tag,World.label_tag,he]
  · intro w _he
    simp only [World.label_read,World.label_else _ _ _ _ (Or.inl hne)]
    exact (avg_point _).le

def sameVector (i : LeafIndex p) (w : World p n) :=
  tag w.K u = tag w.K v ∧ ∃ y,
    (encoding w.K u i).map Prod.snd = some y ∧ (encoding w.K v i).map Prod.snd = some y

theorem vector_pair [Nonempty (WotsWord p)] (hne : v ≠ u) (i : LeafIndex p) :
    prob (sameVector p u v i) ≤ unitRate 136 *
      (1 / (Fintype.card (WotsWord p) : ℝ≥0∞)) := by
  unfold sameVector
  apply le_trans _ (mul_le_mul' (tag_pair p u v hne) le_rfl)
  apply prob_fixed _ _ (World.wordCell u i)
  · intro w he a
    rw [World.word_tag,World.word_tag,he]
  · intro w _he
    let target := (encoding w.K v i).map Prod.snd
    let y := target.getD (Classical.arbitrary (WotsWord p))
    apply le_trans _ ((decodeW_balanced p).landing (2^32) y)
    apply average_mono
    intro a
    apply mark_mono
    rintro ⟨z,hz,hz'⟩
    rw [World.word_read] at hz
    rw [World.word_other _ _ hne] at hz'
    have ey : y = z := by unfold y target; rw [hz']; rfl
    obtain ⟨⟨c,z'⟩,h,he⟩ := Option.map_eq_some_iff.mp hz
    change z' = z at he
    exact ⟨c,by rw [ey,← he]; exact h⟩

def conflict (w : World p n) :=
  w.seeds u = w.seeds v ∨
    (∃ x : Vertex p, sameLabel p u v x w) ∨
    (∃ i : LeafIndex p, sameVector p u v i w)

theorem conflict_bound [Nonempty (WotsWord p)] (hne : v ≠ u) :
    prob (conflict p u v) ≤ pairRate p := by
  have hl := prob_many (label_pair p u v hne)
  have hw := prob_many (vector_pair p u v hne)
  have hc : Fintype.card (LeafIndex p) = 2^p.a := Fintype.card_fin _
  rw [hc,Nat.cast_pow,Nat.cast_ofNat] at hw
  have hs : (Fintype.card (Vertex p) : ℝ≥0∞) ≤ (sites p : ℝ≥0∞) :=
    Nat.cast_le.mpr (sites_bound p)
  unfold conflict
  apply (prob_union _ _).trans
  apply add_le_add (seed p u v hne)
  apply (prob_union _ _).trans
  apply (add_le_add (hl.trans (mul_le_mul' hs le_rfl)) hw).trans
  rw [mul_add]
  exact le_of_eq (by ac_rfl)

theorem conflict_of_not_distinct (w : World p n) (h : ¬Distinct w.seeds w.K) :
    ∃ u : Fin n, ∃ v : Other u, conflict p u v.val w := by
  by_contra hb
  apply h
  constructor
  · intro u v he
    by_contra hne
    exact hb ⟨u,⟨v,Ne.symm hne⟩,Or.inl he⟩
  · intro u v ht x hx he
    by_contra hne
    exact hb ⟨u,⟨v,Ne.symm hne⟩,Or.inr (Or.inl ⟨⟨x,hx⟩,ht,he⟩)⟩
  · intro u v ht i y hu hv
    by_contra hne
    exact hb ⟨u,⟨v,Ne.symm hne⟩,Or.inr (Or.inr ⟨i,ht,y,hu,hv⟩)⟩

theorem bound [Nonempty (WotsWord p)] :
    prob (fun w : World p n => ¬Distinct w.seeds w.K) ≤ setupRate p n := by
  apply (prob_mono (conflict_of_not_distinct p)).trans
  exact prob_pairs (f := fun u v => conflict p u v.val)
    (fun u v => conflict_bound p u v.val v.property)

end Setup
end Graft
end
end
