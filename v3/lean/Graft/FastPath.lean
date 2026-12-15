module
public import Graft.FastKey
@[expose] public section
/-!
# A cached authentication path
Recompute a subtree only as far as the nearest retained row.
-/
noncomputable section
namespace Graft
open Pos Expansion leanSphincs.Transfer
open scoped Classical
def Profile.repair (p : Profile) : ℕ → ℕ
  | 0 => if p.keep 0 then 0 else p.leafCalls
  | k+1 => if p.keep (k+1) then 0 else p.repair k + p.repair k + 1
def Profile.authCalls (p : Profile) := ((List.range p.a).map p.repair).sum

namespace Fast
variable {p : Profile} [Layout p] (H : Table p)
variable (s : Seed) (t : DomainTag)

def pairLabels (k i : ℕ) (x y : Label p) : Labels p :=
  fun v => if v = top k (i*2) then x else y

def left (k : ℕ) (h : k+1 ≤ p.a) (i : Bits (p.a-(k+1))) : Bits (p.a-k) :=
  ⟨i.val*2,lt_trans (Nat.lt_succ_self _) (next_lt (Nat.succ_pos k) h i.isLt)⟩

def right (k : ℕ) (h : k+1 ≤ p.a) (i : Bits (p.a-(k+1))) : Bits (p.a-k) :=
  ⟨i.val*2+1,next_lt (Nat.succ_pos k) h i.isLt⟩

def fetch (C : Cache p) : (k : ℕ) → k ≤ p.a → Bits (p.a-k) → Algo p (Label p)
  | 0,_,i => if hk : p.keep 0 then pure (C 0 hk i) else leaf s t i
  | k+1,h,i => if hk : p.keep (k+1) then pure (C _ hk i) else do
      let x ← fetch C k (by omega) (left k h i)
      let y ← fetch C k (by omega) (right k h i)
      parent t (pairLabels k i.val x y) k h i

theorem fetch_eval (L : Labels p) (hr : Resolved s t H L)
    (k : ℕ) (hk : k ≤ p.a) (i : Bits (p.a-k)) :
    eval H (fetch s t (retain L) k hk i) = L (top k i.val) := by
  induction k with
  | zero =>
    rw [fetch]
    split
    · rw [eval_pure]; rfl
    · exact leaf_eval H s t i L hr
  | succ k ih =>
    rw [fetch]
    split
    · rw [eval_pure]; rfl
    · rw [eval_bind,eval_bind,ih,ih]
      let x := L (top k (i.val*2))
      let y := L (top k (i.val*2+1))
      have e : prescribed (pairLabels k i.val x y) (upperSite k hk i) =
          prescribed L (upperSite k hk i) := by
        apply Dag.prescribed_congr
        intro z hz
        simp only [upperSite,children,Nat.succ_sub_one,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl
        · exact ite_eq_left rfl
        · have ne : top k (i.val*2+1) ≠ top k (i.val*2) := by
            unfold top;split <;> simp
          exact ite_eq_right ne
      change eval H (parent t (pairLabels k i.val x y) _ hk i) = _
      rw [parent,e,eval_map,eval_ask,hash_view]
      exact hr.prescribed _

def path (C : Cache p) (a : Challenge p) := collect p.a fun j =>
  fetch s t C j.val (le_of_lt j.isLt)
    ⟨sibling (group p a / 2^j.val),sibling_shift_lt (group_lt p a) j.isLt⟩

theorem path_eval (L : Labels p) (hr : Resolved s t H L) (a : Challenge p) :
    eval H (path s t (retain L) a) = fun k => L (upperPath p a k) := by
  rw [path,collect_eval]
  funext k
  exact fetch_eval H s t L hr _ _ _

variable [ShortInputs p]
theorem fetch_charge (C : Cache p) (k : ℕ) (hk : k ≤ p.a) (i : Bits (p.a-k)) :
    charge H (fetch s t C k hk i) = p.repair k := by
  induction k with
  | zero =>
    rw [fetch, Profile.repair]
    split <;> simp_all only [charge_pure,leaf_charge]
  | succ k ih =>
    rw [fetch,Profile.repair]
    split
    · rw [charge_pure]
    · rename_i h
      rw [charge_bind,charge_bind,ih,ih,parent_charge,add_assoc]

theorem path_charge (C : Cache p) (a : Challenge p) :
    charge H (path s t C a) = p.authCalls := by
  rw [path,charge_all,Profile.authCalls,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    Finset.sum_range]
  simp only [fetch_charge]

end Fast
end Graft
end
end
