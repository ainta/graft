module
public import Graft.FastLeaf
@[expose] public section
/-!
# Row-by-row evaluation of the upper tree
-/
noncomputable section
namespace Graft.Fast
open Pos Expansion leanSphincs.Transfer
open scoped Classical
variable {p : Profile} [Layout p] {X : Type} (H : Table p)

def collect : (n : ℕ) → (Fin n → Algo p X) → Algo p (Fin n → X)
  | 0,_ => pure Fin.elim0
  | n+1,f => do
    let x ← f 0
    let rest ← collect n (fun i => f i.succ)
    pure (Fin.cons x rest)

theorem collect_eval (n : ℕ) (f : Fin n → Algo p X) :
    eval H (collect n f) = fun i => eval H (f i) := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    rw [collect,eval_bind,eval_bind,ih,eval_pure]
    funext i
    cases i using Fin.cases <;> simp

theorem collect_charge (n : ℕ) (f : Fin n → Algo p X) (k : ℕ)
    (h : ∀ i, charge H (f i) = k) :
    charge H (collect n f) = n*k := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect,charge_bind,charge_bind,charge_pure,add_zero,h,ih _ (fun i => h i.succ),
      Nat.succ_mul,add_comm]

theorem charge_all {n : ℕ} (f : Fin n → Algo p X) :
    charge H (collect n f) = ∑ i, charge H (f i) := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect,charge_bind,charge_bind,charge_pure,add_zero,ih,Fin.sum_univ_succ]

variable (s : Seed) (t : DomainTag)

def upperSite (k : ℕ) (hk : k+1 ≤ p.a) (i : Bits (p.a-(k+1))) : Site p :=
  ⟨.upper (k+1) i.val,⟨by omega,hk,i.isLt⟩,by simp [Raw]⟩

def parent (A : Labels p) (k : ℕ) (hk : k+1 ≤ p.a) (i : Bits (p.a-(k+1))) :
    Algo p (Label p) :=
  (digest p).get <$> ask (.hash t (prescribed A (upperSite k hk i)))

def write (A : Labels p) (k : ℕ) (f : Bits (p.a-k) → Label p) : Labels p :=
  fun v =>
    match v with
    | .leaf i => if h : k = 0 ∧ i < 2^(p.a-k) then f ⟨i,h.2⟩ else A v
    | .upper d i => if h : k = d ∧ i < 2^(p.a-k) then f ⟨i,h.2⟩ else A v
    | _ => A v

def rows : (k : ℕ) → k ≤ p.a → Algo p (Labels p)
  | 0,_ => write 0 0 <$> collect (2^p.a) (leaf (p:=p) s t)
  | k+1,hk => do
    let A ← rows k (by omega)
    write A (k+1) <$> collect (2^(p.a-(k+1))) (parent t A k hk)

def good (A L : Labels p) (d : ℕ) : Prop :=
  ∀ k, k ≤ d → ∀ i, i < 2^(p.a-k) → A (top k i) = L (top k i)

theorem row_here (A : Labels p) (d : ℕ) (f : Bits (p.a-d) → Label p) (i : Bits (p.a-d)) :
    write A d f (top d i.val) = f i := by
  cases d <;> simp [write,top,i.isLt]

theorem row_below (A : Labels p) (d : ℕ) (f : Bits (p.a-d) → Label p) (k : ℕ) (h : k < d)
    (i : ℕ) : write A d f (top k i) = A (top k i) := by
  have hne : d ≠ k := by omega
  have hp : d ≠ 0 := by omega
  unfold top
  split <;> simp [write,hne,hp]


theorem parent_eval (L : Labels p) (h : Resolved s t H L) (A : Labels p) (d : ℕ)
    (hd : d+1 ≤ p.a) (ha : good A L d) (i : Bits (p.a-(d+1))) :
    eval H (parent t A d hd i) = L (top (d+1) i.val) := by
  have hi : i.val*2+1 < 2^(p.a-d) := next_lt (Nat.succ_pos d) hd i.isLt
  have e : prescribed A (upperSite d hd i) = prescribed L (upperSite d hd i) := by
    apply Dag.prescribed_congr
    intro x hx
    simp only [upperSite,children,Nat.succ_sub_one,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ha d le_rfl _ (by omega)
    · exact ha d le_rfl _ hi
  rw [parent,e,eval_map,eval_ask,hash_view]
  exact h.prescribed (upperSite d hd i)

theorem rows_eval (L : Labels p) (h : Resolved s t H L) (d : ℕ) (hd : d ≤ p.a) :
    good (eval H (rows s t d hd)) L d := by
  induction d with
  | zero =>
    intro k hk i hi
    have hx : k = 0 := by omega
    subst k
    rw [rows,eval_map,collect_eval]
    erw [row_here _ 0 _ ⟨i,hi⟩]
    exact leaf_eval H s t _ L h
  | succ d ih =>
    intro k hk i hi
    rw [rows,eval_bind,eval_map,collect_eval]
    rcases Nat.eq_or_lt_of_le hk with rfl|hl
    · erw [row_here _ _ _ ⟨i,hi⟩]
      exact parent_eval H s t L h _ d hd (ih (by omega)) _
    · rw [row_below _ _ _ _ hl]
      exact ih (by omega) k (by omega) i hi

variable [ShortInputs p]

theorem parent_charge (A : Labels p) (d : ℕ) (hd : d+1 ≤ p.a) (i : Bits (p.a-(d+1))) :
    charge H (parent t A d hd i) = 1 := by
  rw [parent,charge_map,charge_ask]
  have h := overrun_block t (prescribed A (upperSite d hd i))
  rw [Profile.extra_small p (by simp [prescribed,upperSite,children])] at h
  have hp := Rpm.positive (Input.hash t (prescribed A (upperSite d hd i)))
  unfold overrun at h
  omega

theorem rows_charge (d : ℕ) (hd : d ≤ p.a) :
    charge H (rows s t d hd) + 2^(p.a-d) = 2^p.a * (p.leafCalls+1) := by
  induction d with
  | zero =>
    rw [rows,charge_map,collect_charge _ _ _ _ (fun i => leaf_charge H s t i)]
    simp [Nat.mul_add]
  | succ d ih =>
    rw [rows,charge_bind,charge_map,collect_charge _ _ _ _ (parent_charge H t _ d hd),mul_one]
    have key : 2^(p.a-d) = 2^(p.a-(d+1))*2 := by
      rw [← pow_succ,show p.a-(d+1)+1 = p.a-d by omega]
    rw [← ih (by omega), key]
    omega

end Graft.Fast
end
end
