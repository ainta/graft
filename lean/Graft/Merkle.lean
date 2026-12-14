module
public import Graft.Combinators

@[expose] public section

/-!
# The three Merkle paths

The combination of initial owners, bottom path to the one-time message,
and top path to the public root all use the same ascent. At each level the
parity of the selected child determines the order of the two hash inputs.
-/

noncomputable section
namespace Graft
open scoped Classical
open Pos

variable {p : Profile} [Layout p]

namespace Frame

def Binary (p : Profile) (f : ℕ → ℕ → Pos) (h x : ℕ) :=
  Pos.Valid p (f (h+1) x) ∧ ¬Pos.Raw p (f (h+1) x) ∧
  Pos.children p (f (h+1) x) = [f h (x*2),f h (x*2+1)]

variable {m : ℕ}

def climb (f : ℕ → ℕ → Pos) (i : ℕ) (proof : Fin m → Label p)
    (hb : ∀ h < m, Binary p f h (i / 2^(h+1))) (a : Frame p (f 0 i)) :
    (n : ℕ) → n ≤ m → Frame p (f n (i / 2^n))
  | 0,_ => relabel (by simp) a
  | n+1,h =>
    let b := hb n h
    let x := i / 2^n
    let y := i / 2^(n+1)
    let u := climb f i proof hb a n (le_of_lt h)
    let v := point (f n (sibling x)) (proof ⟨n,h⟩)
    make _ b.1 b.2.1 (Forest.ordered (f n) x y (shift_parent _ _).symm u v) b.2.2

@[simp] theorem climb_cost (f : ℕ → ℕ → Pos) (i : ℕ) (proof : Fin m → Label p)
    (hb : ∀ h < m, Binary p f h (i / 2^(h+1))) (a : Frame p (f 0 i)) (n : ℕ) (hn : n ≤ m) :
    (climb f i proof hb a n hn).cost = a.cost + n := by
  induction n with
  | zero => simp [climb]
  | succ n ih => rw [climb]; simp only [make_cost,Forest.ordered_cost,point_cost,ih]; omega

theorem climb_holds (f : ℕ → ℕ → Pos) (i : ℕ) (proof : Fin m → Label p)
    (hb : ∀ h < m, Binary p f h (i / 2^(h+1))) (a : Frame p (f 0 i))
    (n : ℕ) (hn : n ≤ m) (P : Test p) :
    (climb f i proof hb a n hn).holds P ↔ a.holds P ∧
      ∀ h : Fin m, h.val < n → P (f h.val (sibling (i / 2^h.val))) (proof h) := by
  induction n with
  | zero => simp [climb]
  | succ n ih =>
    rw [climb]
    simp only [make_holds,Forest.ordered_holds,point_holds,ih]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      refine ⟨ha,fun h hh => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hh) with h'|h'
      · exact hb h h'
      · have he : h = ⟨n,hn⟩ := Fin.ext h'
        subst h
        exact hc
    · rintro ⟨ha,hb⟩
      exact ⟨⟨ha,fun h hh => hb h (Nat.lt_succ_of_lt hh)⟩,hb ⟨n,hn⟩ (Nat.lt_succ_self _)⟩

theorem climb_all (f : ℕ → ℕ → Pos) (i : ℕ) (proof : Fin m → Label p)
    (hb : ∀ h < m, Binary p f h (i / 2^(h+1))) (a : Frame p (f 0 i)) (P : Test p) :
    (climb f i proof hb a m le_rfl).holds P ↔ a.holds P ∧
      ∀ h : Fin m, P (f h.val (sibling (i / 2^h.val))) (proof h) := by
  rw [climb_holds]
  simp

theorem binary_owner (a : Challenge p) (h : ℕ) (hh : h < p.u) :
    Binary p (combined a.1.val) h (a.2.1.val / 2^(h+1)) :=
  ⟨valid_combined p a.1.isLt hh (shift_lt a.2.1.isLt hh),by
    simp [combined,Raw],by simp [combined,children]⟩

theorem binary_lower (a : Challenge p) (h : ℕ) (hh : h < p.b) :
    Binary p (bottom p) h (a.1.val / 2^(h+1)) :=
  ⟨valid_bottom p hh (shift_lt a.1.isLt (le_of_lt (Nat.lt_of_le_of_lt hh Layout.upper))),by
    simp [bottom,Raw],by simp [bottom,children]⟩

theorem binary_top (a : Challenge p) (h : ℕ) (hh : h < p.a) :
    Binary p top h (group p a / 2^(h+1)) :=
  ⟨valid_top p hh (shift_lt (group_lt p a) hh),by simp [top,Raw],by simp [top,children]⟩

abbrev first (a : Challenge p) := start a.1.val 0 a.2.1.val

def owners (a : Challenge p) (proof : Fin p.u → Label p) (x : Frame p (first a)) :
    Frame p (graph p a.1.val) :=
  relabel (show combined a.1.val p.u (a.2.1.val / 2^p.u) = graph p a.1.val by
    rw [Nat.div_eq_of_lt a.2.1.isLt]; rfl)
    (climb (combined a.1.val) a.2.1.val proof (binary_owner a) x p.u le_rfl)

def lowerTree (a : Challenge p) (proof : Fin p.b → Label p) (x : Frame p (graph p a.1.val)) :
    Frame p (encoded p (group p a)) :=
  climb (bottom p) a.1.val proof (binary_lower a) x p.b le_rfl

def upperTree (a : Challenge p) (proof : Fin p.a → Label p) (x : Frame p (.leaf (group p a))) :
    Frame p (root p) :=
  relabel (show top p.a (group p a / 2^p.a) = root p by
    rw [Nat.div_eq_of_lt (group_lt p a)]; rfl)
    (climb top (group p a) proof (binary_top a) x p.a le_rfl)

@[simp] theorem owners_cost (a : Challenge p) (proof : Fin p.u → Label p)
    (x : Frame p (first a)) : (owners a proof x).cost = x.cost + p.u := by
  rw [owners,relabel_cost]
  exact climb_cost (combined a.1.val) a.2.1.val proof (binary_owner a) x p.u le_rfl

@[simp] theorem owners_holds (a : Challenge p) (proof : Fin p.u → Label p)
    (x : Frame p (first a)) (P : Test p) :
    (owners a proof x).holds P ↔ x.holds P ∧ ∀ h, P (ownerPath p a h) (proof h) := by
  rw [owners,relabel_holds]
  exact climb_all (combined a.1.val) a.2.1.val proof (binary_owner a) x P

@[simp] theorem lowerTree_cost (a : Challenge p) (proof : Fin p.b → Label p)
    (x : Frame p (graph p a.1.val)) : (lowerTree a proof x).cost = x.cost + p.b := by
  exact climb_cost (bottom p) a.1.val proof (binary_lower a) x p.b le_rfl

@[simp] theorem lowerTree_holds (a : Challenge p) (proof : Fin p.b → Label p)
    (x : Frame p (graph p a.1.val)) (P : Test p) :
    (lowerTree a proof x).holds P ↔ x.holds P ∧ ∀ h, P (bottomPath p a h) (proof h) := by
  exact climb_all (bottom p) a.1.val proof (binary_lower a) x P

@[simp] theorem upperTree_cost (a : Challenge p) (proof : Fin p.a → Label p)
    (x : Frame p (.leaf (group p a))) : (upperTree a proof x).cost = x.cost + p.a := by
  rw [upperTree,relabel_cost]
  exact climb_cost top (group p a) proof (binary_top a) x p.a le_rfl

@[simp] theorem upperTree_holds (a : Challenge p) (proof : Fin p.a → Label p)
    (x : Frame p (.leaf (group p a))) (P : Test p) :
    (upperTree a proof x).holds P ↔ x.holds P ∧ ∀ h, P (upperPath p a h) (proof h) := by
  rw [upperTree,relabel_holds]
  exact climb_all top (group p a) proof (binary_top a) x P

end Frame
end Graft
end
end
