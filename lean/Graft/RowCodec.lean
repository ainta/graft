module
public import Graft.Discrete
public import Graft.RouteChain
@[expose] public section

/-!
# Encoding a linear transfer row in one integer

For one row, a successor with b = 0 is a common slot with a visits.
Other pairs are distinct slots. Linear evaluation on powers of a base
collects the coefficients of all successors at once. The total row mass
test below prevents carries, including across unoccupied positions.
-/
open Graft.PathMean
namespace Graft.Lane

theorem total_eq (f : ℕ → ℕ) (n : ℕ) :
    total f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Finset.sum_range_succ]

theorem positiveSum_eq (j : ℕ) (f : ℕ → ℕ) :
    positiveSum j f = ∑ i ∈ pos j, f i := by
  rw [positiveSum,total_eq]
  refine Finset.sum_bij (fun i _ => i+1) ?_ ?_ ?_ (by intros; rfl)
  · intro i hi
    simp only [Finset.mem_range] at hi
    rw [mem_pos]
    omega
  · intros; omega
  · intro i hi
    rw [mem_pos] at hi
    exact ⟨i-1,Finset.mem_range.mpr (by omega),by omega⟩

theorem movesSum_eq (j : ℕ) (f : ℕ → ℕ → ℕ) :
    movesSum j f = ∑ z ∈ moves j, f z.1 z.2 := by
  rw [movesSum,positiveSum_eq,moves,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [total_eq,← Finset.sum_filter (p := fun w => i+w ≤ j) (f i)]
  have e : Finset.range (j-i+1) = (Finset.range (j+1)).filter (fun w => i+w ≤ j) := by
    ext w
    rw [mem_pos] at hi
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [e]

namespace Input
abbrev V := ℕ → ℕ
abbrev M := ℕ → ℕ → ℕ
abbrev Row := V → M → ℕ
def pick (z : ℕ × ℕ) (i j : ℕ) := if (i,j) = z then 1 else 0
def coef (R : Row) (z : ℕ × ℕ) := R (fun i => pick z i 0) (pick z)
def read (f : V) (g : M) (z : ℕ × ℕ) := if z.2 = 0 then f z.1 else g z.1 z.2
def Linear (l : ℕ) (R : Row) := ∀ f g,
  R f g = ∑ z ∈ moves l, coef R z * read f g z

variable {R S : Row} {l : ℕ}

theorem Linear.zero : Linear l (fun _ _ => 0) := by
  intro f g
  simp [coef]

theorem Linear.add (h : Linear l R) (k : Linear l S) :
    Linear l (fun f g => R f g + S f g) := by
  intro f g
  dsimp only
  rw [h f g,k f g,← Finset.sum_add_distrib]
  simp only [coef,add_mul]

theorem Linear.mul (w : ℕ) (h : Linear l R) :
    Linear l (fun f g => w * R f g) := by
  intro f g
  dsimp only
  rw [h f g,Finset.mul_sum]
  simp only [coef,mul_assoc]

theorem Linear.sum {ι : Type} (s : Finset ι) (Q : ι → Row)
    (h : ∀ z ∈ s, Linear l (Q z)) : Linear l (fun f g => ∑ z ∈ s, Q z f g) := by
  intro f g
  simp only [coef,Finset.sum_mul]
  rw [Finset.sum_comm (s := moves l)]
  exact Finset.sum_congr rfl fun z hz => h z hz f g

theorem Linear.vector {a : ℕ} (ha : 0 < a) (hl : a ≤ l) :
    Linear l (fun f _ => f a) := by
  intro f g
  rw [Finset.sum_eq_single_of_mem (a,0) (mem_moves.mpr ⟨ha,hl⟩)]
  · simp [coef,pick,read]
  · intro z _ hz
    simp [coef,pick,Ne.symm hz]

theorem Linear.matrix {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hl : a+b ≤ l) :
    Linear l (fun _ g => g a b) := by
  intro f g
  rw [Finset.sum_eq_single_of_mem (a,b) (mem_moves.mpr ⟨ha,hl⟩)]
  · simp [coef,pick,read,hb.ne']
  · intro z _ hz
    simp [coef,pick,Ne.symm hz]

theorem Linear.byDepth (P : Input) (A : Row) (Q : ℕ → Row) (ha : Linear l A)
    (hq : ∀ d < P.L, Linear l (Q d)) :
    Linear l (fun f g => P.byDepth (A f g) (fun d => Q d f g)) := by
  simp only [Input.byDepth,total_eq]
  exact ha.add (Linear.sum _ (fun d f g => 2^(P.L-1-d) * Q d f g)
    (fun d hd => Linear.mul _ (hq d (Finset.mem_range.mp hd))))

theorem linear_row (P : Input) (j k : ℕ) : Linear (j+k) (P.row2 j k) := by
  change Linear (j+k) (fun f g => P.row2 j k f g)
  by_cases hk : k = 0
  · subst k
    simp only [row2,ite_true,Nat.add_zero]
    refine Linear.byDepth P (fun f _ => P.diagonal j f)
      (fun d _ g => P.split d j g) ?_ ?_
    · simp only [diagonal,movesSum_eq]
      refine Linear.sum (moves j) (fun z f _ => P.pair 2 0 j z.1 z.2 * f z.1) ?_
      intro z hz
      rw [mem_moves] at hz
      exact Linear.mul _ (Linear.vector hz.1 (by omega))
    · intro d _
      simp only [split,movesSum_eq]
      refine Linear.sum (moves j) (fun z _ g => if 0 < z.2 then P.root d j z.1 z.2 * g z.1 z.2 else 0) ?_
      intro z hz
      rw [mem_moves] at hz
      by_cases hw : 0 < z.2
      · simp only [hw,ite_true]
        exact Linear.mul _ (Linear.matrix hz.1 hw hz.2)
      · simp only [hw,ite_false]
        exact Linear.zero
  · simp only [row2,hk,ite_false]
    refine Linear.byDepth P (fun f _ => P.common j k f)
      (fun d _ g => P.separate d j k g) ?_ ?_
    · simp only [common,positiveSum_eq]
      refine Linear.sum (pos j) (fun a f _ => ∑ b ∈ pos k, P.one j a * P.one k b * f (a+b)) ?_
      intro a ha
      refine Linear.sum (pos k) (fun b f _ => P.one j a * P.one k b * f (a+b)) ?_
      intro b hb
      rw [mem_pos] at ha hb
      exact Linear.mul _ (Linear.vector (by omega) (by omega))
    · intro d _
      simp only [separate,movesSum_eq]
      refine Linear.sum (moves j) (fun z _ g => ∑ e ∈ moves k,
        P.pair 1 d j z.1 z.2 * P.pair 1 d k e.1 e.2 * g (z.1+e.2) (z.2+e.1)) ?_
      intro z hz
      refine Linear.sum (moves k) (fun e _ g =>
        P.pair 1 d j z.1 z.2 * P.pair 1 d k e.1 e.2 * g (z.1+e.2) (z.2+e.1)) ?_
      intro e he
      rw [mem_moves] at hz he
      exact Linear.mul _ (Linear.matrix (by omega) (by omega) (by omega))

end Input
end Graft.Lane

