module
public import Graft.Automated
public import Graft.LevelBudget
public import Graft.LevelSound
@[expose] public section

/-!
# Reusing the same moment bounds at different population limits

All profiles and graph histories are unchanged. The Young parameter
is recalculated for each population so the second moment can improve
the bound when fewer keys are present.
-/
noncomputable section
namespace Graft.Second
open leanSphincs.MultiUser.Cover
open scoped ENNReal
set_option exponentiation.threshold 1024

def tierFits (N h K F H S : ℕ) : Bool :=
  decide (N * H < allowed K ∧
    N * (S * commonDen + 2^h * F^2) ≤ 2^h * (allowed K - N * H)^2)

def tierTest (p : Profile) (L m : ℕ) (u v : ℕ → ℕ) (k b : ℕ) :=
  tierFits (2^k) p.h b (firstNum p.h signedQuota L u)
    (highNum p.h signedQuota L m u) (secondNum p.h signedQuota L m v)

theorem tier_estimate {N h K F H S n : ℕ} (hc : tierFits N h K F H S = true)
    (hn : n ≤ N) :
    ∃ w : ℝ, 0 < w ∧
      w/2 + n * ((normalized S / 2^h + (normalized F)^2)/(2*w) + normalized H) ≤
        (K:ℝ)/2^200 := by
  simp only [tierFits,decide_eq_true_eq] at hc
  let W := allowed K - N * H
  have hW : 0 < W := Nat.sub_pos_of_lt hc.1
  have hD : (0:ℝ) < commonDen := Nat.cast_pos.mpr den_pos
  refine ⟨normalized W,div_pos (Nat.cast_pos.mpr hW) hD,?_⟩
  have hq : (N:ℝ) * ((S:ℝ)*commonDen + 2^h*(F:ℝ)^2) ≤ 2^h*(W:ℝ)^2 := by
    exact_mod_cast hc.2
  have hle : (n:ℝ) ≤ N := Nat.cast_le.mpr hn
  refine (young_budget (by positivity) hD (Nat.cast_pos.mpr hW) (Nat.cast_nonneg _)
    (Nat.cast_nonneg H) hle hq).trans_eq ?_
  rw [← normalized_allowed,normalized]
  have he : W + N * H = allowed K := Nat.sub_add_cancel hc.1.le
  rw [← Nat.cast_mul,← Nat.cast_add,he]

structure CheckedTiers (p : Profile) (L m : ℕ) (u v : ℕ → ℕ) : Prop where
  hm : m ≤ L
  hx : signedQuota < (L+2) * 2^p.h
  hu : ∀ s ≤ L, selectionMean s (instanceFraction (Covers p)) ≤ (u s:ℝ) / 2^336
  hv : ∀ s ≤ m, selectionMean s (fun X => instanceFraction (Covers p) X ^ 2) ≤
    (v s:ℝ) / 2^336

theorem checked_tiers {p : Profile} [Nonempty (Word p)] {P : Lane.Input}
    {L m : ℕ} {u v : ℕ → ℕ} (h : P.Verified p) (hl : L ≤ 92)
    (hu : ∀ s ≤ L, P.firstNum s = u s) (hv : ∀ s ≤ m, P.jointNum s = v s)
    (hk : m ≤ L ∧ signedQuota < (L+2) * 2^p.h) : CheckedTiers p L m u v := by
  refine ⟨hk.1,hk.2,?_,?_⟩
  · intro s hs
    rw [← hu s hs]
    exact h.first_bound (hs.trans hl)
  · intro s hs
    rw [← hv s hs]
    exact h.joint_bound (hs.trans (hk.1.trans hl))

theorem CheckedTiers.single {p : Profile} [Nonempty (Word p)] {L m : ℕ} {u v : ℕ → ℕ}
    (h : CheckedTiers p L m u v) {b : ℕ}
    (hc : firstNum p.h signedQuota L u ≤ allowed b) :
    maxCover p 1 Rpm.limit ≤ Rpm.fraction200 b := by
  let B := makeLevels p L m u v h.hm h.hx h.hu h.hv
  have hf : WSum B.P B.u B.L + B.T = normalized (firstNum p.h signedQuota L u) :=
    firstNum_eq p.h signedQuota L u
  apply (coverMax_one (Covers p) p.h signedQuota _ B.first).trans
  apply ENNReal.ofReal_le_ofReal
  refine hf.trans_le (le_trans (b := normalized (allowed b)) ?_ ?_)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)
  · rw [normalized_allowed]

theorem CheckedTiers.cover {p : Profile} [Nonempty (Word p)] {L m : ℕ} {u v : ℕ → ℕ}
    (h : CheckedTiers p L m u v) {k b : ℕ} (hc : tierTest p L m u v k b = true)
    (n : ℕ) (hn : n ≤ 2^k) :
    maxCover p n Rpm.limit ≤ Rpm.fraction200 b := by
  let B := makeLevels p L m u v h.hm h.hx h.hu h.hv
  have hf : WSum B.P B.u B.L + B.T = normalized (firstNum p.h signedQuota L u) :=
    firstNum_eq p.h signedQuota L u
  have ht : WSum B.P (high B.u B.m) B.L + B.T =
      normalized (highNum p.h signedQuota L m u) :=
    highNum_eq p.h signedQuota L m u
  have hs : WSum B.P B.v B.m = normalized (secondNum p.h signedQuota L m v) :=
    levelSum_eq p.h signedQuota L m v
  unfold tierTest at hc
  obtain ⟨w,hw,hle⟩ := tier_estimate hc hn
  apply (B.maximum (covers_mono p) n w hw).trans
  apply ENNReal.ofReal_le_ofReal
  rw [Levels.second,hf,ht,hs]
  exact hle

end Graft.Second
end
end
