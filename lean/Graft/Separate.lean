module
public import Graft.Assignment

@[expose] public section

/-!
# Distinct active inputs

A collision of 136-bit public prefixes alone is allowed. In that case a
second coincidence at the same vertex, or a coincidence of the accepted
one-time vector at the same leaf, is excluded. The latter condition is
used for authentication. This file needs only the former condition and
distinct seeds to show that active inputs are distinct.
-/

noncomputable section
namespace Graft
open Pos Vault
open scoped Classical

variable {p : Profile} [Layout p] {n : ℕ}

theorem Site.child [Nonempty (WotsWord p)] (s : Site p) :
    ∃ x, x ∈ children p s.val := by
  obtain ⟨v,hv,hn⟩ := s
  dsimp only
  cases v with
  | guard i l o k x z =>
    have h := lt_of_le_of_ne hv.2.2.2 hn
    simp [children,h]
  | node i l o d x z =>
    rw [children]
    split
    · exact ⟨_,List.mem_cons_self⟩
    · by_cases hd : d < p.L
      · exact ⟨.node i l o (d+1) (x*2) 0,List.mem_append_right _ (by simp [descend,hd])⟩
      · have hL := Nat.le_antisymm hv.2.1 (le_of_not_gt hd)
        obtain ⟨k,hk⟩ := Layout.terminal (p := p)
        exact ⟨.guard i l o k.val x 0,List.mem_append_left _
          ((guards_mem p).mpr ⟨k.val,k.isLt,by rw [Profile.depth_fin,hk,hL],rfl⟩)⟩
  | chain i k z =>
    have h := lt_of_le_of_ne hv.2.2 hn
    simp [children,h]
  | leaf i =>
    obtain ⟨j,_⟩ := wots_positive (Classical.arbitrary (WotsWord p))
    exact ⟨.chain i j.val 0,List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩⟩
  | _ => exact ⟨_,List.mem_cons_self⟩

structure Distinct (S : Seeds n) (K : Vault p n) : Prop where
  seeds : Function.Injective S
  vertex : ∀ u v, tag K u = tag K v → ∀ x, Valid p x → labels K u x = labels K v x → u = v
  vector : ∀ u v, tag K u = tag K v → ∀ i y,
    (encoding K u i).map Prod.snd = some y →
    (encoding K v i).map Prod.snd = some y → u = v

variable {S : Seeds n} {K : Vault p n}

theorem Distinct.pk (hd : Distinct S K) : Function.Injective (Vault.pk K) :=
  fun u v he => hd.vertex u v (congrArg (fun z : PublicKey p => z.1) he) (root p) (valid_root p) (congrArg (fun z : PublicKey p => z.2) he)

theorem Distinct.child (hd : Distinct S K) {u v : Fin n} (ht : tag K u = tag K v)
    {i : LeafIndex p} (he : child K u i = child K v i) : u = v :=
  hd.vertex u v ht _ (valid_encoded p i.isLt) he

theorem Distinct.block [Nonempty (WotsWord p)] (hd : Distinct S K)
    {u v : Fin n} (ht : tag K u = tag K v)
    (s : Site p) (he : prescribed (labels K u) s = prescribed (labels K v) s) : u = v := by
  obtain ⟨x,hx⟩ := Site.child s
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hx
  apply hd.vertex u v ht x (children_valid p s.property.1 hx)
  unfold prescribed at he
  have h : pointsAt (labels K u) (children p s.val) = pointsAt (labels K v) (children p s.val) :=
    eq_of_heq (Sigma.mk.inj he).2
  rw [← hj]
  exact congrFun h j

namespace Assign

variable (S : Seeds n) (A : Assignment p n) (K : Vault p n) (u : Fin n)

def Match (k : Ticket p) : Input p → Prop
  | .derive s => k = .derive ∧ S u = s
  | .guards t i s => k = .batch (.inl i) ∧ tag K u = t ∧ S u = s
  | .wots t i s => k = .batch (.inr i) ∧ tag K u = t ∧ S u = s
  | .pre _ => False
  | .salt t s m => k = .salt m ∧ tag K u = t ∧ S u = s
  | .hash t b => k = .node b.1 ∧ tag K u = t ∧ prescribed (labels K u) b.1 = b
  | .encode t i x c =>
    k = .word i c ∧ tag K u = t ∧ child K u i = x ∧ Search.Active (word K u i) c
  | .trial key m r c => ∃ j,
    k = .route j c ∧ pk K u = key ∧ saltFor K u m = r ∧
    A u j = some m ∧ Search.Active (route K u j) c

theorem match_of_place {k : Ticket p} {q : Input p}
    (hp : place S A K u k = some q) : Match S A K u k q := by
  cases k with
  | batch b =>
    cases b <;> simp only [place,Batch.query,Option.some.injEq] at hp <;> subst q <;> exact ⟨rfl,rfl,rfl⟩
  | word i c =>
    rw [place] at hp
    split at hp
    · obtain rfl := Option.some.inj hp
      exact ⟨rfl,rfl,rfl,by assumption⟩
    · contradiction
  | route j c =>
    rw [place] at hp
    split at hp
    · obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp hp
      exact ⟨j,rfl,rfl,rfl,hm,by assumption⟩
    · contradiction
  | _ => simp only [place,Option.some.injEq] at hp; subst q; simp [Match,prescribed]

variable {S A K}

theorem separated [Nonempty (WotsWord p)] (hd : Distinct S K) (ha : A.Unique) :
    (program S A).Separated K := by
  rintro ⟨u,k⟩ ⟨v,j⟩ q h₁ h₂
  have hx := match_of_place S A K u (k := k) (q := q) h₁
  have hy := match_of_place S A K v (k := j) (q := q) h₂
  cases q <;> simp only [Match] at hx hy
  case derive => exact Prod.ext (hd.seeds (hx.2.trans hy.2.symm)) (hx.1.trans hy.1.symm)
  case hash b => exact Prod.ext (hd.block (hx.2.1.trans hy.2.1.symm) b.1
      (hx.2.2.trans hy.2.2.symm)) (hx.1.trans hy.1.symm)
  case encode => exact Prod.ext (hd.child (hx.2.1.trans hy.2.1.symm)
      (hx.2.2.1.trans hy.2.2.1.symm)) (hx.1.trans hy.1.symm)
  case trial key m r c =>
    obtain ⟨z,hz,hk,_,hm,_⟩ := hx
    obtain ⟨z',hz',hk',_,hm',_⟩ := hy
    obtain rfl := hd.pk (hk.trans hk'.symm)
    obtain rfl := ha u z z' m hm hm'
    exact Prod.ext rfl (hz.trans hz'.symm)
  all_goals exact Prod.ext (hd.seeds (hx.2.2.trans hy.2.2.symm)) (hx.1.trans hy.1.symm)

end Assign
end Graft
end
end
