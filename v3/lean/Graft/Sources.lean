module
public import Graft.Circuit

@[expose] public section

/-!
# Source of an honest label

Every raw vertex is one disjoint chunk of the corresponding secret
expansion. Every other vertex is the high part of one addressed
digest. The projection depends only on the vertex.
-/

noncomputable section
namespace Graft
open Expansion Pos
open scoped Classical

abbrev Batch (p : Profile) := GraphIndex p ⊕ LeafIndex p

namespace Batch

variable {p : Profile} [Layout p]

def query (s : Seed) (t : DomainTag) : Batch p → Input p
  | .inl i => .guards t i s
  | .inr i => .wots t i s

def count (p : Profile) : Batch p → ℕ
  | .inl _ => (blocks p).length
  | .inr _ => p.z

theorem bound (b : Batch p) : count p b * p.width ≤ maxBytes := by
  cases b with
  | inl => exact guard_size _
  | inr => exact chain_size _

theorem query_inj {s s' : Seed} {t t' : DomainTag} {a b : Batch p}
    (h : query s t a = query s' t' b) : s = s' ∧ t = t' ∧ a = b := by
  cases a <;> cases b <;> simp only [query,Input.guards.injEq,Input.wots.injEq,
    Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h ⊢
  all_goals exact ⟨h.2.2,h.1,h.2.1⟩

end Batch

abbrev Origin (p : Profile) := {v : Pos // Valid p v ∧ Raw p v}

namespace Origin

variable {p : Profile} [Layout p]

def locate : Origin p → Batch p × ℕ
  | ⟨.guard i l o k x _,⟨⟨hi,_,_⟩,_,_,_⟩,_⟩ =>
    (.inl ⟨i,hi⟩, number p l o k x)
  | ⟨.chain i k _,⟨hi,_,_⟩,_⟩ => (.inr ⟨i,hi⟩, k)
  | ⟨.node ..,_,h⟩ | ⟨.combine ..,_,h⟩ | ⟨.lower ..,_,h⟩
  | ⟨.leaf ..,_,h⟩ | ⟨.upper ..,_,h⟩ => False.elim h

theorem inspect (v : Origin p) :
    (∃ i l o k x, v.val = .guard i l o k x (p.guard k)) ∨
    (∃ i k, v.val = .chain i k (p.wmax k)) := by
  obtain ⟨v,hv,hr⟩ := v
  cases v <;> simp only [Raw] at hr
  case guard => exact Or.inl ⟨_,_,_,_,_,by dsimp only; rw [hr]⟩
  case chain => exact Or.inr ⟨_,_,by dsimp only; rw [hr]⟩

theorem locate_bound (v : Origin p) : (locate v).2 < Batch.count p (locate v).1 := by
  obtain ⟨v,hv,hr⟩ := v
  cases v <;> simp only [Raw] at hr
  case guard =>
    exact number_lt p hv.1.2.1 hv.1.2.2 hv.2.1 hv.2.2.1
  case chain => exact hv.2.1

theorem locate_injective : Function.Injective (locate (p := p)) := by
  rintro ⟨v,hv,hr⟩ ⟨w,hw,hs⟩ eq
  apply Subtype.ext
  cases v <;> simp only [Raw] at hr
  all_goals cases w <;> simp only [Raw] at hs
  all_goals simp only [locate,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,false_and] at eq
  case guard.guard =>
    have h := number_inj p hv.1.2.1 hv.1.2.2 hv.2.1 hv.2.2.1 eq.2
    simp only [Prod.mk.injEq] at h
    have hi := congrArg Fin.val eq.1
    dsimp only at hi ⊢
    rw [hr,hs,hi,h.1,h.2.1,h.2.2.1,h.2.2.2]
  case chain.chain =>
    have hi := congrArg Fin.val eq.1
    dsimp only at hi ⊢
    rw [hr,hs,hi,eq.2]

theorem fit (v : Origin p) : ((locate v).2+1) * p.width ≤ maxBytes :=
  (Nat.mul_le_mul_right _ (locate_bound v)).trans (Batch.bound _)

def cell (v : Origin p) := chunk p (locate v).2 (fit v)

theorem cell_separate {v w : Origin p} (hne : v ≠ w) (he : (locate v).1 = (locate w).1)
    (x : Answer) (y : Label p) : (cell v).get ((cell w).set x y) = (cell v).get x :=
  chunk_separate p _ _ (fun hn => hne (locate_injective (Prod.ext he hn))) x y

theorem cell_view (v : Origin p) (s : Seed) (t : DomainTag) (x : Answer) :
    (cell v).get ((Batch.query s t (locate v).1).view x) = (cell v).get x := by
  have h := Nat.mul_le_mul_right p.width (locate_bound v)
  have hc := chunk_cut p (fit v) h x
  have key (b : Batch p) : (Batch.query s t b).view x =
      (0,cut (Batch.count p b * p.width) x.2) := by cases b <;> rfl
  rw [key]
  exact hc

end Origin

end Graft
end
end
