module
public import Graft.Lanes
@[expose] public section

/-!
# Exact iteration of the outside-visit averages

At the start of a layer a score lies in [0,1]. We represent its upper
bound on a grid with step 2^(-336). Both auxiliary count coordinates
saturate at nine. A step multiplies the denominator by t, the number
of slots or initial owners, and uses only integer operations.
-/
namespace Graft.Lane
def unitN : ℕ := 2^336
theorem unitN_pos : 0 < unitN := by decide +kernel
theorem unitN_lt : unitN < base := by decide +kernel

def limit (t n : ℕ) : ℕ := unitN * t^n

theorem limit_lt {t n : ℕ} (ht : t ≤ 64) (hn : n ≤ 92) : limit t n < base := by
  have he := Nat.mul_le_mul_left unitN ((Nat.pow_le_pow_left ht n).trans
    (Nat.pow_le_pow_right (by decide : 0 < 64) hn))
  exact lt_of_le_of_lt he (by decide +kernel)

theorem limit_succ (t n : ℕ) : limit t (n+1) = t * limit t n := by
  rw [limit,limit,pow_succ]
  ring

def v (x i : ℕ) := get x (min i 9)
def m (x i j : ℕ) := get x (10 * min i 9 + min j 9)
def writeV (f : ℕ → ℕ) := pack (fun i => min (f i) unitN) 10
def writeM (g : ℕ → ℕ → ℕ) := pack (fun i => min (g (i/10) (i%10)) unitN) 100

theorem v_write (f : ℕ → ℕ) (i : ℕ) :
    v (writeV f) i = min (f (min i 9)) unitN := by
  unfold v writeV
  rw [get_pack (fun _ _ => lt_of_le_of_lt (min_le_right _ _) unitN_lt) (by omega)]

theorem m_write (g : ℕ → ℕ → ℕ) (i j : ℕ) :
    m (writeM g) i j = min (g (min i 9) (min j 9)) unitN := by
  unfold m writeM
  rw [get_pack (fun _ _ => lt_of_le_of_lt (min_le_right _ _) unitN_lt) (by omega)]
  rw [show (10*min i 9 + min j 9)/10 = min i 9 by omega,
      show (10*min i 9 + min j 9)%10 = min j 9 by omega]

def GoodV (x : ℕ) := ∀ i, v x i ≤ unitN
def GoodM (x : ℕ) := ∀ i j, m x i j ≤ unitN

theorem goodV_write (f : ℕ → ℕ) : GoodV (writeV f) := by
  intro i
  rw [v_write]
  exact min_le_right _ _

theorem goodM_write (g : ℕ → ℕ → ℕ) : GoodM (writeM g) := by
  intro i j
  rw [m_write]
  exact min_le_right _ _

def moveV (x : ℕ) := move x 10 1 (fun i => decide (i < 9))
def moveA (x : ℕ) := move x 100 10 (fun i => decide (i/10 < 9))
def moveB (x : ℕ) := move x 100 1 (fun i => decide (i%10 < 9))

theorem moveV_eq (x i : ℕ) : v (moveV x) i = v x (i+1) := by
  unfold moveV v
  rw [get_move _ _ _ _ (by omega)]
  simp only [decide_eq_true_eq]
  split <;> congr 1 <;> omega

theorem moveA_eq (x i j : ℕ) : m (moveA x) i j = m x (i+1) j := by
  unfold moveA m
  rw [get_move _ _ _ _ (by omega)]
  simp only [decide_eq_true_eq]
  split <;> congr 1 <;> omega

theorem moveB_eq (x i j : ℕ) : m (moveB x) i j = m x i (j+1) := by
  unfold moveB m
  rw [get_move _ _ _ _ (by omega)]
  simp only [decide_eq_true_eq]
  split <;> congr 1 <;> omega

def walkV (t x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => let y := walkV t x n; (t-1)*y + moveV y

def walkM (t x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => let y := walkM t x n; (t-2)*y + moveA y + moveB y

variable {t x n : ℕ}

theorem linV (ht : 1 ≤ t) {b : ℕ} (h : ∀ i, v x i ≤ b) (hb : t*b < base) (i : ℕ) :
    v ((t-1)*x + moveV x) i = (t-1)*v x i + v x (i+1) ∧
    v ((t-1)*x + moveV x) i ≤ t*b := by
  have l (j : ℕ) : (t-1)*v x j + v (moveV x) j ≤ t*b := by
    rw [moveV_eq]
    have p := Nat.add_le_add (Nat.mul_le_mul_left (t-1) (h j)) (h (j+1))
    rwa [← Nat.succ_mul,show (t-1).succ = t by omega] at p
  have hz (j : ℕ) : get 0 j = 0 := by simp [get_eq]
  have g (j : ℕ) (hj : j < 10) : (t-1)*get x j + get (moveV x) j + get 0 j < base := by
    rw [hz,Nat.add_zero]
    have r := lt_of_le_of_lt (l j) hb
    simpa only [v,min_eq_left (show j ≤ 9 by omega)] using r
  have z := get_lin _ _ _ _ g (show min i 9 < 10 by omega)
  rw [hz,Nat.add_zero,Nat.add_zero] at z
  change v _ i = (t-1) * v x i + v (moveV x) i at z
  rw [z]
  exact ⟨by rw [moveV_eq],l i⟩

theorem linM (ht : 2 ≤ t) {b : ℕ} (h : ∀ i j, m x i j ≤ b) (hb : t*b < base)
    (i j : ℕ) :
    m ((t-2)*x + moveA x + moveB x) i j =
      (t-2)*m x i j + m x (i+1) j + m x i (j+1) ∧
    m ((t-2)*x + moveA x + moveB x) i j ≤ t*b := by
  have l (a c : ℕ) : (t-2)*m x a c + m (moveA x) a c + m (moveB x) a c ≤ t*b := by
    rw [moveA_eq,moveB_eq]
    have p := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (t-2) (h a c))
      (h (a+1) c)) (h a (c+1))
    rw [← Nat.succ_mul,← Nat.succ_mul,show (t-2).succ.succ = t by omega] at p
    exact p
  have g (k : ℕ) (hk : k < 100) :
      (t-2)*get x k + get (moveA x) k + get (moveB x) k < base := by
    have r := lt_of_le_of_lt (l (k/10) (k%10)) hb
    simpa only [m,show 10 * min (k/10) 9 + min (k%10) 9 = k by omega] using r
  have z := get_lin _ _ _ _ g (show 10 * min i 9 + min j 9 < 100 by omega)
  change m _ i j = (t-2) * m x i j + m (moveA x) i j + m (moveB x) i j at z
  rw [z]
  exact ⟨by rw [moveA_eq,moveB_eq],l i j⟩

theorem boundV (ht : 2 ≤ t) (ht' : t ≤ 64) (hx : GoodV x) (hn : n ≤ 92) :
    ∀ i, v (walkV t x n) i ≤ limit t n := by
  induction n with
  | zero => simpa only [GoodV,walkV,limit,pow_zero,Nat.mul_one] using hx
  | succ n ih =>
    have hb := limit_lt ht' hn
    rw [limit_succ] at hb ⊢
    exact fun i => (linV (by omega : 1 ≤ t) (ih (by omega)) hb i).2

theorem boundM (ht : 2 ≤ t) (ht' : t ≤ 64) (hx : GoodM x) (hn : n ≤ 92) :
    ∀ i j, m (walkM t x n) i j ≤ limit t n := by
  induction n with
  | zero => simpa only [GoodM,walkM,limit,pow_zero,Nat.mul_one] using hx
  | succ n ih =>
    have hb := limit_lt ht' hn
    rw [limit_succ] at hb ⊢
    exact fun i j => (linM ht (ih (by omega)) hb i j).2

theorem walkV_eq (ht : 2 ≤ t) (ht' : t ≤ 64) (hx : GoodV x) (hn : n+1 ≤ 92)
    (i : ℕ) : v (walkV t x (n+1)) i =
      (t-1)*v (walkV t x n) i + v (walkV t x n) (i+1) := by
  have hb := limit_lt ht' hn
  rw [limit_succ] at hb
  exact (linV (by omega : 1 ≤ t) (boundV ht ht' hx (by omega : n ≤ 92)) hb i).1

theorem walkM_eq (ht : 2 ≤ t) (ht' : t ≤ 64) (hx : GoodM x) (hn : n+1 ≤ 92)
    (i j : ℕ) : m (walkM t x (n+1)) i j = (t-2)*m (walkM t x n) i j +
      m (walkM t x n) (i+1) j + m (walkM t x n) i (j+1) := by
  have hb := limit_lt ht' hn
  rw [limit_succ] at hb
  exact (linM ht (boundM ht ht' hx (by omega : n ≤ 92)) hb i j).1

end Graft.Lane

