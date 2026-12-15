module
public import Graft.Circuit
public import Graft.Paths

@[expose] public section

/-!
# Ordered hashes, chain walks and Merkle ascents

Every combinator preserves the exact number of hash queries and an
equivalence describing the supplied proof points, for any predicate on
positions and label values.
-/

noncomputable section
namespace Graft
open scoped Classical

variable {p : Profile} [Layout p] {vs : List Pos}

namespace Frame

def relabel {x y : Pos} (h : x = y) (a : Frame p x) : Frame p y := h ▸ a

@[simp] theorem relabel_cost {x y : Pos} (h : x = y) (a : Frame p x) :
    (relabel h a).cost = a.cost := by subst y; rfl

@[simp] theorem relabel_holds {x y : Pos} (h : x = y) (a : Frame p x) (P : Test p) :
    (relabel h a).holds P ↔ a.holds P := by subst y; rfl

end Frame

namespace Forest

def row (f : ℕ → Pos) : (ks : List ℕ) → (∀ k ∈ ks, Frame p (f k)) →
    Forest p vs → Forest p (ks.map f ++ vs)
  | [],_,tail => tail
  | k::ks,g,tail => cons (g k List.mem_cons_self)
      (row f ks (fun j h => g j (List.mem_cons_of_mem _ h)) tail)

theorem row_cost (f : ℕ → Pos) (ks : List ℕ) (g : ∀ k ∈ ks, Frame p (f k))
    (tail : Forest p vs) (w : ℕ → ℕ) (h : ∀ k hk, (g k hk).cost = w k) :
    (row f ks g tail).cost = (ks.map w).sum + tail.cost := by
  induction ks with
  | nil => simp [row]
  | cons k ks ih =>
    simp only [row,cons_cost,h,List.map_cons,List.sum_cons]
    rw [ih _ (fun j hj => h j _), Nat.add_assoc]

theorem row_holds (f : ℕ → Pos) (ks : List ℕ) (g : ∀ k ∈ ks, Frame p (f k))
    (tail : Forest p vs) (P : Test p) :
    (row f ks g tail).holds P ↔ (∀ k hk, (g k hk).holds P) ∧ tail.holds P := by
  induction ks with
  | nil => simp [row]
  | cons k ks ih =>
    rw [row,cons_holds,ih]
    constructor
    · rintro ⟨ha,hb,hc⟩
      refine ⟨?_,hc⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact ha
      · exact hb j hj
    · rintro ⟨ha,hc⟩
      exact ⟨ha _ _,fun j hj => ha j _,hc⟩

def ordered (f : ℕ → Pos) (x y : ℕ) (h : x / 2 = y)
    (a : Frame p (f x)) (b : Frame p (f (sibling x))) :
    Forest p [f (y*2), f (y*2+1)] :=
  if he : x%2 = 0 then
    let h₁ : x = y*2 := by omega
    let h₂ : sibling x = y*2+1 := by rw [sibling,ite_eq_left he]; omega
    cons (Frame.relabel (congrArg f h₁) a) (cons (Frame.relabel (congrArg f h₂) b) nil)
  else
    let h₁ : x = y*2+1 := by omega
    let h₂ : sibling x = y*2 := by rw [sibling,ite_eq_right he]; omega
    cons (Frame.relabel (congrArg f h₂) b) (cons (Frame.relabel (congrArg f h₁) a) nil)

@[simp] theorem ordered_cost (f : ℕ → Pos) (x y : ℕ) (h : x / 2 = y)
    (a : Frame p (f x)) (b : Frame p (f (sibling x))) :
    (ordered f x y h a b).cost = a.cost + b.cost := by
  unfold ordered
  split <;> simp [Nat.add_comm]

@[simp] theorem ordered_holds (f : ℕ → Pos) (x y : ℕ) (h : x / 2 = y)
    (a : Frame p (f x)) (b : Frame p (f (sibling x))) (P : Test p) :
    (ordered f x y h a b).holds P ↔ a.holds P ∧ b.holds P := by
  unfold ordered
  split <;> simp [and_comm]

end Forest

namespace Frame

def Link (p : Profile) (x y : Pos) := Pos.Valid p x ∧ ¬Pos.Raw p x ∧ Pos.children p x = [y]

def walk (f : ℕ → Pos) : (n : ℕ) → (∀ k, k < n → Link p (f k) (f (k+1))) →
    Frame p (f n) → Frame p (f 0)
  | 0,_,a => a
  | n+1,h,a =>
    let hv := h n (Nat.lt_succ_self _)
    walk f n (fun k hk => h k (Nat.lt_succ_of_lt hk))
      (make (f n) hv.1 hv.2.1 (Forest.cons a Forest.nil) hv.2.2)

@[simp] theorem walk_cost (f : ℕ → Pos) (n : ℕ)
    (h : ∀ k, k < n → Link p (f k) (f (k+1))) (a : Frame p (f n)) :
    (walk f n h a).cost = a.cost + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih]; simp; omega

@[simp] theorem walk_holds (f : ℕ → Pos) (n : ℕ)
    (h : ∀ k, k < n → Link p (f k) (f (k+1))) (a : Frame p (f n)) (P : Test p) :
    (walk f n h a).holds P ↔ a.holds P := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih]; simp

end Frame
end Graft
end
end
