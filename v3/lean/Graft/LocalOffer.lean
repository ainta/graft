module
public import Graft.LocalBox
public import Graft.LocalSplit

@[expose] public section

/-!
# What one slot exposes

A divergent opening supplies the full edge at the first different bit,
the specified digits along the common path, and nothing beyond it.
At a target visited at least once, even zero digits have witnesses.
Consequently the word test uses exactly the componentwise maximum.
-/

noncomputable section
namespace Graft.Local
open PathMean leanSphincs.MultiUser.Cover
open scoped Classical

variable {p : Profile} {s d : ℕ}

def offer (x : Slot p) (src : Entry p) : Box p := fun i =>
  if i.val < p.L then
    if slotPrefix p src.1 i.val = slotPrefix p x i.val then
      if slotPrefix p src.1 (i.val+1) = slotPrefix p x (i.val+1)
      then src.2.val i else Fin.last _
    else 0
  else if src.1 = x then src.2.val i else 0

def ceiling (S : Visitors s) (C : Column p s) (x : Slot p) : Box p :=
  fun i => S.sup fun u => offer x (C u) i

theorem offer_exact (x : Slot p) (w : Word p) : offer x (x,w) = w.val := by
  funext i
  simp [offer]

theorem ceiling_le (S : Visitors s) (C : Column p s) (x : Slot p) (m : Box p) :
    ceiling S C x ≤ m ↔ ∀ u ∈ S, offer x (C u) ≤ m := by
  constructor
  · exact fun h u hu i => (Finset.le_sup (f := fun z => offer x (C z) i) hu).trans (h i)
  · exact fun h i => Finset.sup_le_iff.mpr fun u hu => h u hu i

theorem offer_split {x y : Slot p} (h : Splits x y d) (w : Word p) (i : Coord p) :
    offer x (y,w) i =
      if i.val < d then w.val i else if i.val = d then Fin.last _ else 0 := by
  have hd := h.1
  have he : y ≠ x := (split_ne h).symm
  rcases lt_trichotomy i.val d with hi|hi|hi
  · have a := prefix_stable hi.le hd.le h.2.1
    have b := prefix_stable hi hd.le h.2.1
    simp [offer,hi,hi.trans hd,a,b]
  · simp [offer,hi,hd,h.2.1,Ne.symm h.2.2]
  · have ha : slotPrefix p y i.val ≠ slotPrefix p x i.val := by
      intro hh
      by_cases hl : i.val ≤ p.L
      · exact h.2.2 (prefix_stable hi hl hh.symm)
      · have hl' : p.L - i.val = 0 := by omega
        simp only [slotPrefix,hl',pow_zero,Nat.div_one] at hh
        exact he (Fin.ext hh)
    simp [offer,ha,he,not_lt.mpr hi.le,ne_of_gt hi]

variable [Terminal p]

theorem supplies_offer (x : Slot p) (w : Word p) (src : Entry p) (i : Coord p) :
    Supplies p src (x,w) i ↔
      (src.1 = x ∨ (i.val < p.L ∧
        slotPrefix p src.1 i.val = slotPrefix p x i.val)) ∧ w.val i ≤ offer x src i := by
  by_cases hi : i.val < p.L
  · by_cases hp : slotPrefix p src.1 i.val = slotPrefix p x i.val
    · by_cases hc : slotPrefix p src.1 (i.val+1) = slotPrefix p x (i.val+1)
      · simp [Supplies,offer,hi,hp,hc]
      · simp [Supplies,offer,hi,hp,hc,Fin.le_last]
    · have he : src.1 ≠ x := fun h => hp (by rw [h])
      simp [Supplies,offer,hi,hp,he]
  · by_cases hs : src.1 = x
    · simp [Supplies,offer,hi,Terminal.guard,hs,prefix_last]
    · have hx : src.1.val ≠ x.val := fun h => hs (Fin.ext h)
      simp [Supplies,offer,hi,Terminal.guard,hs,prefix_last,hx]

theorem cover_iff (S : Visitors s) (C : Column p s) (x : Slot p) (w : Word p)
    (hv : 0 < visits S C x) :
    localCover S C (x,w) ↔ w.val ≤ ceiling S C x := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hv
  obtain ⟨hu,hx⟩ := Finset.mem_inter.mp hu
  have ex : (C u).1 = x := mem_hits.mp hx
  constructor
  · intro h i
    obtain ⟨v,hv',he⟩ := h.2 i
    exact ((supplies_offer _ _ _ _).mp he).2.trans
      (Finset.le_sup (f := fun z => offer x (C z) i) hv')
  · intro h
    refine ⟨⟨u,hu,ex⟩,fun i => ?_⟩
    obtain ⟨v,hv',he⟩ := Finset.exists_mem_eq_sup S ⟨u,hu⟩ (fun z => offer x (C z) i)
    have hvv : w.val i ≤ offer x (C v) i := (h i).trans_eq he
    by_cases ok : (C v).1 = x ∨
        (i.val < p.L ∧ slotPrefix p (C v).1 i.val = slotPrefix p x i.val)
    · exact ⟨v,hv',(supplies_offer _ _ _ _).mpr ⟨ok,hvv⟩⟩
    · have hz : offer x (C v) i = 0 := by
        unfold offer
        split
        · rename_i hi
          exact ite_eq_right (fun he => ok (Or.inr ⟨hi,he⟩))
        · exact ite_eq_right (fun he => ok (Or.inl he))
      refine ⟨u,hu,(supplies_offer _ _ _ _).mpr ⟨Or.inl ex,?_⟩⟩
      exact (hvv.trans_eq hz).trans (Fin.zero_le _)

theorem wordPart_eq (S : Visitors s) (C : Column p s) (x : Slot p)
    (hv : 0 < visits S C x) :
    wordPart S C x = (count (ceiling S C x) : ℝ) / n p := by
  rw [← card_under,← card_word]
  simp only [wordPart,mean,ind,cover_iff _ _ _ _ hv,Finset.sum_boole,Under,
    Fintype.card_subtype]

end Graft.Local
end
end
