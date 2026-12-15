module
public import Graft.LevelWeights

@[expose] public section

/-!
# Fixed point level sums

The graph occupancy weights and the conditional means each have
denominator 2^336. Their products and the real bounds obtained by
summing them have the common denominator 2^672.
-/

set_option exponentiation.threshold 1024

namespace Graft.Second
open leanSphincs.MultiUser.Cover

def levelSum (h r L q : ℕ) (u : ℕ → ℕ) : ℕ :=
  (List.ofFn fun i : Fin (q+1) => levelP h r L i.val * u i.val).sum

def above (u : ℕ → ℕ) (m j : ℕ) := if j ≤ m then 0 else u j

def firstNum (h r L : ℕ) (u : ℕ → ℕ) :=
  levelSum h r L L u + levelT h r L * levelScale

def highNum (h r L m : ℕ) (u : ℕ → ℕ) :=
  firstNum h r L (above u m)

def secondNum (h r L m : ℕ) (v : ℕ → ℕ) :=
  levelSum h r L m v

def signedQuota : ℕ := 33981680
def userLimit : ℕ := 2^40
def singleLimit : ℕ := 1000000000000000000
def commonDen : ℕ := levelScale^2
def allowed (K : ℕ) := K * 2^472

/-- The multi-user inequality is squared only after testing positivity
of the remainder, which supplies the positive Young parameter. -/
def fitsBudget (h K F H S : ℕ) : Bool :=
  decide (F ≤ allowed singleLimit ∧
    userLimit * H < allowed K ∧
    userLimit * (S * commonDen + 2^h * F^2) ≤
      2^h * (allowed K - userLimit * H)^2)

def checkBudget (h L m K : ℕ) (u v : ℕ → ℕ) : Bool :=
  decide (m ≤ L ∧ signedQuota < (L+2) * 2^h) &&
    fitsBudget h K (firstNum h signedQuota L u) (highNum h signedQuota L m u)
      (secondNum h signedQuota L m v)

noncomputable section

def normalized (x : ℕ) := (x : ℝ) / commonDen

theorem scaled_eq (x : ℕ) : scaled x = (x:ℝ) / 2^336 := by
  simp only [scaled,levelScale,Nat.cast_pow,Nat.cast_ofNat]

theorem normalized_eq (x : ℕ) : normalized x = (x:ℝ) / (levelScale:ℝ)^2 := by
  simp only [normalized,commonDen,Nat.cast_pow]

theorem normalized_add (x y : ℕ) : normalized (x + y * levelScale) =
    normalized x + scaled y := by
  have hD : (0:ℝ) < levelScale := Nat.cast_pos.mpr scale_pos
  rw [normalized_eq,normalized_eq,scaled,Nat.cast_add,Nat.cast_mul]
  field_simp

theorem normalized_allowed (K : ℕ) : normalized (allowed K) = (K:ℝ) / 2^200 := by
  have h : commonDen = 2^200 * 2^472 := by decide +kernel
  rw [normalized,allowed,h,Nat.cast_mul,Nat.cast_mul]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  exact mul_div_mul_right _ _ (show (2:ℝ)^472 ≠ 0 by positivity)

theorem levelSum_eq (h r L q : ℕ) (u : ℕ → ℕ) :
    WSum (fun j => scaled (levelP h r L j)) (fun j => scaled (u j)) q =
      normalized (levelSum h r L q u) := by
  rw [WSum,normalized_eq,levelSum,List.sum_ofFn,Nat.cast_sum,Finset.sum_div]
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [scaled,div_mul_div_comm,pow_two,Nat.cast_mul]

theorem firstNum_eq (h r L : ℕ) (u : ℕ → ℕ) :
    WSum (fun j => scaled (levelP h r L j)) (fun j => scaled (u j)) L +
      scaled (levelT h r L) = normalized (firstNum h r L u) := by
  rw [levelSum_eq,firstNum,normalized_add]

theorem highNum_eq (h r L m : ℕ) (u : ℕ → ℕ) :
    WSum (fun j => scaled (levelP h r L j)) (high (fun j => scaled (u j)) m) L +
      scaled (levelT h r L) = normalized (highNum h r L m u) := by
  have he : high (fun j => scaled (u j)) m = fun j => scaled (above u m j) := by
    funext j
    by_cases hj : j ≤ m <;> simp [high,above,hj,scaled]
  rw [he,firstNum_eq,highNum]

end
end Graft.Second
end
