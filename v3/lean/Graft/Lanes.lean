module
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Concurrent exact arithmetic on bounded natural numbers

A value in a row uses 1024 bits. During the outside-visit calculation
all denominators stay implicit. Addition and multiplication by a scalar
act separately on rows whenever the stated no-carry hypotheses hold.
No machine arithmetic or native decision procedure is used.
-/
namespace Graft.Lane
def width : ℕ := 1024
def base : ℕ := 2^width
theorem base_pos : 0 < base := by decide +kernel

def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack f n + (f n <<< (width*n))

def get (x i : ℕ) := (x >>> (width*i)) % base

theorem get_eq (x i : ℕ) : get x i = x / base^i % base := by
  rw [get,Nat.shiftRight_eq_div_pow,base,pow_mul]

theorem get_lt (x i : ℕ) : get x i < base := Nat.mod_lt _ base_pos

theorem pack_succ (f : ℕ → ℕ) (n : ℕ) :
    pack f (n+1) = pack f n + base^n * f n := by
  rw [pack,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm,base]

theorem pack_mod (x n : ℕ) : pack (get x) n = x % base^n := by
  induction n with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih => rw [pack_succ,ih,get_eq,Nat.mod_pow_succ]

theorem pack_lt {f : ℕ → ℕ} (n : ℕ) (hf : ∀ i < n, f i < base) :
    pack f n < base ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ,pow_succ]
    have e := Nat.mul_le_mul_left (base^n) (hf n (Nat.lt_succ_self _))
    rw [Nat.mul_succ] at e
    have h := ih (fun i hi => hf _ (Nat.lt_succ_of_lt hi))
    omega

theorem get_pack {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < base) {i : ℕ}
    (hi : i < n) : get (pack f n) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack_succ,get_eq]
    have h : ∀ j < n, f j < base := fun j hj => hf _ (Nat.lt_succ_of_lt hj)
    by_cases he : i = n
    · subst i
      have hb := Nat.pow_pos base_pos (n := n)
      rw [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt (pack_lt n h),
        Nat.zero_add,Nat.mod_eq_of_lt (hf _ hi)]
    · have hi' : i < n := by omega
      have hp : base^i * base ∣ base^n := by
        rw [← pow_succ]
        exact pow_dvd_pow _ hi'
      obtain ⟨c,hc⟩ := hp
      rw [← Nat.mod_mul_right_div_self,hc,mul_assoc,Nat.add_mul_mod_self_left,
        Nat.mod_mul_right_div_self,← get_eq]
      exact ih h hi'

theorem get_of_mod {x n : ℕ} {f : ℕ → ℕ}
    (he : x % base^n = pack f n % base^n) (hf : ∀ i < n, f i < base)
    {i : ℕ} (hi : i < n) : get x i = f i := by
  have hp : base^i * base ∣ base^n := by rw [← pow_succ]; exact pow_dvd_pow _ hi
  rw [get_eq,← Nat.mod_mul_right_div_self,← Nat.mod_mod_of_dvd x hp,he,
    Nat.mod_mod_of_dvd _ hp,Nat.mod_mul_right_div_self,← get_eq]
  exact get_pack hf hi

theorem pack_lin (f g l : ℕ → ℕ) (t n : ℕ) :
    pack (fun i => t * f i + g i + l i) n = t * pack f n + pack g n + pack l n := by
  induction n with
  | zero => simp [pack]
  | succ n ih => simp only [pack_succ,ih]; ring

theorem get_lin {n : ℕ} (t x y z : ℕ)
    (h : ∀ i < n, t * get x i + get y i + get z i < base) {i : ℕ} (hi : i < n) :
    get (t*x+y+z) i = t * get x i + get y i + get z i := by
  refine get_of_mod (f := fun i => t * get x i + get y i + get z i) ?_ h hi
  rw [pack_lin,pack_mod,pack_mod,pack_mod]
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

def mask (n : ℕ) (q : ℕ → Bool) :=
  pack (fun i => if q i then base-1 else 0) n

def move (x n step : ℕ) (q : ℕ → Bool) :=
  ((x >>> (width*step)) &&& mask n q) ||| (x &&& mask n (fun i => !q i))

theorem get_mask {n i : ℕ} (hi : i < n) (q : ℕ → Bool) :
    get (mask n q) i = if q i then base-1 else 0 := by
  apply get_pack _ hi
  intro j _
  have := base_pos
  split <;> omega

theorem get_and (x y i : ℕ) : get (x &&& y) i = get x i &&& get y i := by
  rw [get,Nat.shiftRight_and_distrib,base,Nat.and_mod_two_pow]
  rfl

theorem get_or (x y i : ℕ) : get (x ||| y) i = get x i ||| get y i := by
  rw [get,Nat.shiftRight_or_distrib,base,Nat.or_mod_two_pow]
  rfl

private theorem and_base {x b : ℕ} (h : x < b) (k : ℕ) (hk : b = 2^k) :
    x &&& (b-1) = x := by
  subst b
  exact Nat.and_two_pow_sub_one_of_lt_two_pow h

theorem get_full (x i : ℕ) : get x i &&& (base-1) = get x i :=
  and_base (get_lt x i) width rfl

theorem get_move (x n step : ℕ) (q : ℕ → Bool) {i : ℕ} (hi : i < n) :
    get (move x n step q) i = if q i then get x (i+step) else get x i := by
  rw [move,get_or,get_and,get_and,get_mask hi,get_mask hi]
  cases hq : q i <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,
    ite_false,Nat.and_zero,Nat.zero_or,Nat.or_zero,get_full]
  rw [get,← Nat.shiftRight_add,← mul_add,add_comm step i]
  rfl

end Graft.Lane

