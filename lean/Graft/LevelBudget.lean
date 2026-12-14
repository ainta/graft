module
public import Graft.LevelTotals

@[expose] public section

/-!
# From conditional moments to graph coverage

The single-user result uses the first moment. For many users, subtract
the high-occupancy charge from the target and take the remainder as the
Young parameter. The last budget check is the resulting squared
inequality, entirely over natural numbers.
-/

set_option exponentiation.threshold 1024
set_option maxHeartbeats 800000

noncomputable section
namespace Graft.Second

open scoped ENNReal
open leanSphincs.MultiUser.Cover

theorem young_budget {B D N n F H S W : ℝ}
    (hb : 0 < B) (hd : 0 < D) (hw : 0 < W)
    (hs : 0 ≤ S) (hh : 0 ≤ H) (hn : n ≤ N)
    (hquad : N * (S * D + B * F^2) ≤ B * W^2) :
    W/D/2 + n * ((S/D/B + (F/D)^2)/(2*(W/D)) + H/D) ≤ (W + N*H)/D := by
  have h₁ : N * ((S/D/B + (F/D)^2)/(2*(W/D))) ≤ W/D/2 := by
    field_simp
    exact hquad
  have h₂ : 0 ≤ (S/D/B + (F/D)^2)/(2*(W/D)) + H/D := by positivity
  refine (add_le_add_right (mul_le_mul_of_nonneg_right hn h₂) _).trans ?_
  rw [mul_add]
  linarith only [h₁,show (W + N*H)/D = W/D + N*(H/D) by ring]

theorem den_pos : 0 < commonDen := Nat.pow_pos scale_pos

theorem single_budget {h K F H S : ℕ} (hc : fitsBudget h K F H S = true) :
    normalized F ≤ (1000000000000000000 : ℝ)/2^200 := by
  simp only [fitsBudget,decide_eq_true_eq] at hc
  refine le_trans (b := normalized (allowed singleLimit)) ?_ ?_
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc.1) (Nat.cast_nonneg _)
  · rw [normalized_allowed,singleLimit,Nat.cast_ofNat]

theorem many_budget {h K F H S n : ℕ} (hc : fitsBudget h K F H S = true)
    (hn : n ≤ 2^40) :
    ∃ w : ℝ, 0 < w ∧
      w/2 + n * ((normalized S / 2^h + (normalized F)^2)/(2*w) + normalized H) ≤
        (K:ℝ)/2^200 := by
  simp only [fitsBudget,decide_eq_true_eq] at hc
  let W := allowed K - userLimit * H
  have hW : 0 < W := Nat.sub_pos_of_lt hc.2.1
  have hD : (0:ℝ) < commonDen := Nat.cast_pos.mpr den_pos
  refine ⟨normalized W,div_pos (Nat.cast_pos.mpr hW) hD,?_⟩
  have hq : (userLimit:ℝ) * ((S:ℝ)*commonDen + 2^h*(F:ℝ)^2) ≤ 2^h*(W:ℝ)^2 := by
    exact_mod_cast hc.2.2
  have hle : (n:ℝ) ≤ userLimit := Nat.cast_le.mpr hn
  refine (young_budget (by positivity) hD (Nat.cast_pos.mpr hW) (Nat.cast_nonneg _)
    (Nat.cast_nonneg H) hle hq).trans_eq ?_
  rw [← normalized_allowed,normalized]
  have he : W + userLimit * H = allowed K := Nat.sub_add_cancel hc.2.1.le
  rw [← Nat.cast_mul,← Nat.cast_add,he]

variable (p : Profile) [Nonempty (Word p)]
variable (L m : ℕ) (u v : ℕ → ℕ)

def makeLevels (hm : m ≤ L) (hx : signedQuota < (L+2) * 2^p.h)
    (hu : ∀ s ≤ L, selectionMean s (instanceFraction (Covers p)) ≤ (u s : ℝ) / 2^336)
    (hv : ∀ s ≤ m, selectionMean s (fun X => instanceFraction (Covers p) X ^ 2) ≤
        (v s : ℝ) / 2^336) :
    Levels (instanceFraction (Covers p)) p.h signedQuota where
  L := L
  m := m
  P j := scaled (levelP p.h signedQuota L j)
  u j := scaled (u j)
  v j := scaled (v j)
  T := scaled (levelT p.h signedQuota L)
  hm := hm
  hu j hj := (hu j hj).trans_eq (scaled_eq _).symm
  hv j hj := (hv j hj).trans_eq (scaled_eq _).symm
  hP := levelP_bound p.h signedQuota L
  hT := levelT_bound p.h signedQuota L hx

theorem level_cover (p : Profile) [Nonempty (Word p)] (L m K : ℕ) (u v : ℕ → ℕ)
    (hu : ∀ s ≤ L, selectionMean s (instanceFraction (Covers p)) ≤ (u s : ℝ) / 2^336)
    (hv : ∀ s ≤ m, selectionMean s (fun X => instanceFraction (Covers p) X ^ 2) ≤
        (v s : ℝ) / 2^336)
    (hk : checkBudget p.h L m K u v = true) :
    maxCover p 1 32610000 ≤ ENNReal.ofReal ((1000000000000000000:ℝ)/2^200) ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 2^40 →
      maxCover p n 32610000 ≤ ENNReal.ofReal ((K:ℝ)/2^200) := by
  simp only [checkBudget,Bool.and_eq_true,decide_eq_true_eq] at hk
  let B := makeLevels p L m u v hk.1.1 hk.1.2 hu hv
  have hf : WSum B.P B.u B.L + B.T = normalized (firstNum p.h signedQuota L u) :=
    firstNum_eq p.h signedQuota L u
  have ht : WSum B.P (high B.u B.m) B.L + B.T =
      normalized (highNum p.h signedQuota L m u) :=
    highNum_eq p.h signedQuota L m u
  have hs : WSum B.P B.v B.m = normalized (secondNum p.h signedQuota L m v) :=
    levelSum_eq p.h signedQuota L m v
  constructor
  · apply (coverMax_one (Covers p) p.h signedQuota _ B.first).trans
    exact ENNReal.ofReal_le_ofReal (hf.trans_le (single_budget hk.2))
  · intro n _ hn
    obtain ⟨w,hw,hle⟩ := many_budget hk.2 hn
    apply (B.maximum (covers_mono p) n w hw).trans
    apply ENNReal.ofReal_le_ofReal
    rw [Levels.second,hf,ht,hs]
    exact hle

end Graft.Second
end
end
