module
public import Graft.FastRows
@[expose] public section
/-!
# Dependency-closed signing groups

One WOTS key binds the 2^b graphs with a common upper index. A signing
query recomputes only those graphs and their lower tree.
-/
noncomputable section
namespace Graft.Fast
open Pos Expansion leanSphincs.Transfer
open scoped Classical
variable {p : Profile} [Layout p]

def bucket (p : Profile) : Pos → Option ℕ
  | .guard i .. | .node i .. | .combine i .. => some (i/2^p.b)
  | .lower d i => some (i/2^(p.b-d))
  | _ => none

@[simp] theorem bucket_combined (p : Profile) (i h x : ℕ) :
    bucket p (combined i h x) = some (i/2^p.b) := by
  unfold combined; split <;> rfl

@[simp] theorem bucket_bottom (p : Profile) (d i : ℕ) :
    bucket p (bottom p d i) = some (i/2^(p.b-d)) := by
  unfold bottom; split
  · rename_i he; subst d
    rw [graph,bucket_combined,Nat.sub_zero]
  · rfl

theorem shrink {k h x : ℕ} (hk : 0 < k) (hh : k ≤ h) :
    (x*2)/2^(h-(k-1)) = x/2^(h-k) ∧ (x*2+1)/2^(h-(k-1)) = x/2^(h-k) := by
  rw [show h-(k-1) = h-k+1 by omega]
  have aux (n : ℕ) : n / 2^(h-k+1) = n / 2 / 2^(h-k) := by
    rw [Nat.div_div_eq_div_mul,pow_succ,mul_comm 2]
  rw [aux,aux,show (x*2)/2 = x by omega,show (x*2+1)/2 = x by omega]
  exact ⟨rfl,rfl⟩

theorem bucket_child {v w : Pos} {i : ℕ} (hv : Valid p v)
    (h : bucket p v = some i) (hw : w ∈ children p v) : bucket p w = some i := by
  cases v with
  | guard x l o k y z =>
    simp only [children] at hw
    split at hw
    · rw [List.mem_singleton] at hw; subst w; exact h
    · simp at hw
  | node x l o d y z =>
    simp only [children] at hw
    split at hw
    · rw [List.mem_singleton] at hw; subst w; exact h
    · rcases List.mem_append.mp hw with he|he
      · obtain ⟨k,_,_,rfl⟩ := (guards_mem p).mp he
        exact h
      · unfold descend at he
        split at he
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl <;> exact h
        · split at he
          · rw [List.mem_singleton] at he; subst w; exact h
          · simp at he
  | combine x d y =>
    simp only [children,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> rw [bucket_combined] <;> exact h
  | lower d x =>
    have hs := shrink (x:=x) hv.1 hv.2.1
    simp only [children,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · rw [bucket_bottom,hs.1]; exact h
    · rw [bucket_bottom,hs.2]; exact h
  | _ => simp [bucket] at h

theorem bucket_request (a : Challenge p) (l : Fin p.r) (k : Coord p) :
    bucket p (request p a l k) = some (group p a) := by
  unfold request
  split <;> rfl

theorem bucket_bottomPath (a : Challenge p) (d : Fin p.b) :
    bucket p (bottomPath p a d) = some (group p a) := by
  rw [bottomPath,bucket_bottom,show p.b-d.val = (p.b-d.val-1)+1 by have := d.isLt;omega]
  have aux (n : ℕ) : n / 2^(p.b-d.val-1+1) = n / 2 / 2^(p.b-d.val-1) := by
    rw [Nat.div_div_eq_div_mul,pow_succ,mul_comm 2]
  rw [aux,sibling_div,← aux,Nat.div_div_eq_div_mul,← pow_add,
    show d.val + (p.b-d.val-1+1) = p.b by have := d.isLt; omega]
  rfl

def index (i : LeafIndex p) (j : Bits p.b) : GraphIndex p :=
  ⟨i.val*2^p.b+j.val,by
    rw [← p.a_add,pow_add]
    have h := Nat.mul_le_mul_right (2^p.b) (show i.val+1 ≤ 2^p.a from i.isLt)
    rw [Nat.succ_mul] at h
    exact (Nat.add_lt_add_left j.isLt _).trans_le h⟩

def within (p : Profile) (x : ℕ) : Bits p.b :=
  ⟨x%2^p.b,Nat.mod_lt _ (by positivity)⟩

theorem own_index (i : LeafIndex p) {x : ℕ} (h : x/2^p.b = i.val) :
    (index i (within p x)).val = x := by
  change i.val * 2^p.b + x%2^p.b = x
  rw [← h,mul_comm]
  exact Nat.div_add_mod _ _

end Graft.Fast
end
end
