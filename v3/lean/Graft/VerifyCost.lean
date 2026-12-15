module
public import Graft.Permutation
@[expose] public section
/-!
# Exact verifier costs

A circuit step is one logical hash, but a WOTS leaf spans more than
one rate block. Track the additional permutation calls for the actual
byte preimages at every step, including early rejection.
-/
noncomputable section
namespace Graft
open Pos Expansion leanSphincs.Transfer
open scoped Classical
variable {p : Profile} [Layout p] {X : Type} {goal : Labels p → X}
  {avail : (Pos → Prop) → Prop} {v : Pos} {vs : List Pos}

class ShortInputs (p : Profile) : Prop where
  width : p.width = 21
  eth : p.eth
  fan : ∀ d : Fin (p.L+1),
    (Layer.guardList p d.val).length + (if d.val < p.L then 2 else 1) ≤ 4

def Profile.extraBlocks (p : Profile) (arity : ℕ) := (32 + arity*p.width)/136
def Profile.permutations (p : Profile) := p.verifyCalls + p.extraBlocks p.z

def overrun (x : Input p) := Rpm.weight x - 1

theorem overrun_block (t : DomainTag) (b : Block p) :
    overrun (Input.hash t b) = p.extraBlocks (Pos.children p b.1.val).length := by
  simp only [overrun,Rpm.weight,Input.bytes,List.length_append,Address.header_length,
    Input.body,Bytes.labels_length,Block.length,Input.usesX,Profile.extraBlocks]
  simp

def Circuit.extra (c : Circuit p X goal avail) (t : DomainTag) (H : Table p) :=
  ((traceH H (c.run t)).map overrun).sum

variable (t : DomainTag) (H : Table p)

@[simp] theorem Forest.nil_extra : (Forest.nil : Forest p []).extra t H = 0 := by
  simp [Circuit.extra,Forest.nil]

@[simp] theorem Frame.point_extra (v : Pos) (x : Label p) :
    (Frame.point v x).extra t H = 0 := by simp [Circuit.extra,Frame.point]

@[simp] theorem Forest.cons_extra (a : Frame p v) (b : Forest p vs) :
    (Forest.cons a b).extra t H = a.extra t H + b.extra t H := by
  simp only [Circuit.extra,Forest.cons,traceH_bind,traceH_map,List.map_append,List.sum_append]

@[simp] theorem Frame.make_extra (v : Pos) (hv : Pos.Valid p v) (hn : ¬Pos.Raw p v)
    (xs : Forest p vs) (he : Pos.children p v = vs) :
    (Frame.make v hv hn xs he).extra t H = xs.extra t H + p.extraBlocks vs.length := by
  subst vs
  simp only [Frame.make,Frame.join,Circuit.extra,traceH_bind,traceH_map,traceH_ask,
    List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
    overrun_block,Nat.add_zero]

@[simp] theorem Frame.relabel_extra {x y : Pos} (h : x = y) (a : Frame p x) :
    (Frame.relabel h a).extra t H = a.extra t H := by subst y; rfl

@[simp] theorem Forest.relabel_extra {x y : List Pos} (h : x = y) (a : Forest p x) :
    (Forest.relabel h a).extra t H = a.extra t H := by subst y; rfl

theorem Forest.row_extra (f : ℕ → Pos) (ks : List ℕ) (g : ∀ k ∈ ks, Frame p (f k))
    (tail : Forest p vs) (h : ∀ k hk, (g k hk).extra t H = 0) :
    (Forest.row f ks g tail).extra t H = tail.extra t H := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [Forest.row,Forest.cons_extra,h,Nat.zero_add]
    exact ih _ (fun j hj => h j _)

@[simp] theorem Forest.ordered_extra (f : ℕ → Pos) (x y : ℕ) (h : x / 2 = y)
    (a : Frame p (f x)) (b : Frame p (f (sibling x))) :
    (Forest.ordered f x y h a b).extra t H = a.extra t H + b.extra t H := by
  unfold Forest.ordered
  split <;> erw [Forest.cons_extra,Forest.cons_extra,Frame.relabel_extra,Frame.relabel_extra,
    Forest.nil_extra,Nat.add_zero]
  exact Nat.add_comm _ _

variable [ShortInputs p]

theorem Profile.extra_small (p : Profile) [ShortInputs p] {d : ℕ} (h : d ≤ 4) :
    p.extraBlocks d = 0 := by
  rw [Profile.extraBlocks,ShortInputs.width]
  omega

@[simp] theorem Frame.walk_extra (f : ℕ → Pos) (n : ℕ)
    (h : ∀ k, k < n → Link p (f k) (f (k+1))) (a : Frame p (f n)) :
    (walk f n h a).extra t H = a.extra t H := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,ih,make_extra,Forest.cons_extra,Forest.nil_extra]
    rw [Profile.extra_small p (by simp)]
    simp

namespace Layer
variable (a : Challenge p) (l : Fin p.r) (s : Coord p → Label p)
theorem guardPoint_extra (d k : ℕ) (hk : k ∈ guardList p d) :
    (guardPoint a l s d k hk).extra t H = 0 := by
  simp only [guardPoint,Frame.walk_extra,Frame.point_extra]

theorem merge_extra (d : ℕ) (hd : d ≤ p.L) (tail : Forest p (suffix a l d)) :
    (merge a l s d hd tail).extra t H = tail.extra t H := by
  erw [merge,Frame.make_extra,Forest.row_extra t H _ _ _ _ (guardPoint_extra t H a l s d)]
  rw [Nat.add_eq_left,List.length_append,List.length_map]
  apply Profile.extra_small
  refine le_trans (Nat.add_le_add_left ?_ _) (ShortInputs.fan (p := p) ⟨d,Nat.lt_succ_of_le hd⟩)
  simp only [suffix,descend]
  split
  · simp
  · split <;> simp

theorem branch_extra (d : ℕ) (hd : d < p.L) (x : Frame p (atDepth a l (d+1))) :
    (branch a l s d hd x).extra t H = x.extra t H := by
  simp only [branch,Forest.relabel_extra,Forest.ordered_extra,Frame.walk_extra,Frame.point_extra,
    Nat.add_zero]

theorem ascend_extra (d : ℕ) (hd : d ≤ p.L) (x : Frame p (atDepth a l d)) :
    (ascend a l s d hd x).extra t H = x.extra t H := by
  induction d with
  | zero => rfl
  | succ d ih => rw [ascend,ih,merge_extra,branch_extra]

theorem run_extra (tail : Forest p (next a l)) :
    (run a l s tail).extra t H = tail.extra t H := by
  rw [run,Frame.relabel_extra,ascend_extra,merge_extra]

theorem stack_extra (u : Openings p) (j : Fin p.r) :
    (stack a u j).extra t H = 0 := by
  rw [stack,run_extra]
  split
  · rename_i hn
    rw [Forest.relabel_extra,Forest.cons_extra,Forest.nil_extra,stack_extra u ⟨j.val+1,hn⟩]
  · rw [Forest.relabel_extra,Forest.nil_extra]
termination_by p.r - j.val
decreasing_by omega

end Layer

namespace Frame
variable {m : ℕ}

theorem climb_extra (f : ℕ → ℕ → Pos) (i : ℕ) (proof : Fin m → Label p)
    (hb : ∀ h < m, Binary p f h (i / 2^(h+1))) (a : Frame p (f 0 i)) (n : ℕ) (hn : n ≤ m) :
    (climb f i proof hb a n hn).extra t H = a.extra t H := by
  induction n with
  | zero => rw [climb,relabel_extra]
  | succ n ih =>
    rw [climb,make_extra,Forest.ordered_extra,point_extra,ih]
    rw [Profile.extra_small p (by simp)]
    simp

theorem wotsPoint_extra (a : Challenge p) (w : WotsWord p) (s : Fin p.z → Label p)
    (k : ℕ) (hk : k ∈ List.range p.z) :
    (wotsPoint a w s k hk).extra t H = 0 := by
  simp only [wotsPoint,walk_extra,point_extra]

theorem wotsLeaf_extra (a : Challenge p) (w : WotsWord p) (s : Fin p.z → Label p) :
    (wotsLeaf a w s).extra t H = p.extraBlocks p.z := by
  erw [wotsLeaf,make_extra,Forest.row_extra t H _ _ _ _ (wotsPoint_extra t H a w s), Forest.nil_extra, Nat.zero_add]
  simp

end Frame

theorem Signature.below_extra (s : Signature p) (a : Challenge p) :
    (s.below a).extra t H = 0 := by
  erw [Signature.below,Frame.lowerTree,Frame.climb_extra,Frame.owners,Frame.relabel_extra,
    Frame.climb_extra,Frame.route,Layer.stack_extra]

theorem Signature.above_extra (s : Signature p) (a : Challenge p) (w : WotsWord p) :
    (s.above a w).extra t H = p.extraBlocks p.z := by
  erw [Signature.above,Frame.upperTree,Frame.relabel_extra,Frame.climb_extra,
    Frame.wotsLeaf_extra]

end Graft
end
end
