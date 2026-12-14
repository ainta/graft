module
public import Graft.TierBound
@[expose] public section

/-!
# Sign-mode security at the four Automated population thresholds

All tiers use a fixed public parameter set per theorem. The number of
users only changes the upper bound in the security game.
-/
noncomputable section
namespace Graft.Rpm
open leanSphincs.Model Lane Second
open scoped Classical
set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1024

/-- The common level certificate for GRAFT-ETH-Verify. -/
private theorem levels_v1 : CheckedTiers v1 70 44 uV1 vV1 := by
  let _ := Local.inhabited_word v1
  exact checked_tiers tested_v1 (by decide) first_v1_checked joint_v1_checked budget_v1

theorem many_v1_10 :
    StronglyUnforgeable (scheme v1) (2^10) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 143 := by
  let _ := Local.inhabited_word v1
  exact tier_security parameters_v1 sharp_v1 (by decide) (by decide)
    (levels_v1.cover (k := 10) (b := 143) (by decide +kernel))

theorem many_v1_20 :
    StronglyUnforgeable (scheme v1) (2^20) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 140 := by
  let _ := Local.inhabited_word v1
  exact tier_security parameters_v1 sharp_v1 (by decide) (by decide)
    (levels_v1.cover (k := 20) (b := 140) (by decide +kernel))

theorem many_v1_30 :
    StronglyUnforgeable (scheme v1) (2^30) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 135 := by
  let _ := Local.inhabited_word v1
  exact tier_security parameters_v1 sharp_v1 (by decide) (by decide)
    (levels_v1.cover (k := 30) (b := 135) (by decide +kernel))

/-- The common level certificate for GRAFT-ETH-Short. -/
private theorem levels_short143 : CheckedTiers short143 57 23 uShort143 vShort143 := by
  let _ := Local.inhabited_word short143
  exact checked_tiers tested_short143 (by decide) first_short143_checked joint_short143_checked budget_short143

theorem many_short143_10 :
    StronglyUnforgeable (scheme short143) (2^10) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 143 := by
  let _ := Local.inhabited_word short143
  exact tier_security parameters_short143 sharp_short143 (by decide) (by decide)
    (levels_short143.cover (k := 10) (b := 143) (by decide +kernel))

theorem many_short143_20 :
    StronglyUnforgeable (scheme short143) (2^20) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 140 := by
  let _ := Local.inhabited_word short143
  exact tier_security parameters_short143 sharp_short143 (by decide) (by decide)
    (levels_short143.cover (k := 20) (b := 140) (by decide +kernel))

theorem many_short143_30 :
    StronglyUnforgeable (scheme short143) (2^30) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 135 := by
  let _ := Local.inhabited_word short143
  exact tier_security parameters_short143 sharp_short143 (by decide) (by decide)
    (levels_short143.cover (k := 30) (b := 135) (by decide +kernel))

/-- The common level certificate for GRAFT-ETH-Steady. -/
private theorem levels_steady : CheckedTiers steady 92 42 uSteady vSteady := by
  let _ := Local.inhabited_word steady
  exact checked_tiers tested_steady (by decide) first_steady_checked joint_steady_checked budget_steady

theorem many_steady_10 :
    StronglyUnforgeable (scheme steady) (2^10) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 143 := by
  let _ := Local.inhabited_word steady
  exact tier_security parameters_steady sharp_steady (by decide) (by decide)
    (levels_steady.cover (k := 10) (b := 143) (by decide +kernel))

theorem many_steady_20 :
    StronglyUnforgeable (scheme steady) (2^20) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 140 := by
  let _ := Local.inhabited_word steady
  exact tier_security parameters_steady sharp_steady (by decide) (by decide)
    (levels_steady.cover (k := 20) (b := 140) (by decide +kernel))

theorem many_steady_30 :
    StronglyUnforgeable (scheme steady) (2^30) [({.signTarget},32_610_000)]
      {.direct,.sign,.verifier} 135 := by
  let _ := Local.inhabited_word steady
  exact tier_security parameters_steady sharp_steady (by decide) (by decide)
    (levels_steady.cover (k := 30) (b := 135) (by decide +kernel))

end Graft.Rpm
end
end
