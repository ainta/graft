module
public import Graft.LevelSound
public import Graft.TestedInputs
public import Graft.LevelRunsV1
public import Graft.LevelRunsShort143
public import Graft.LevelRunsSteady
public import Graft.LevelChecked
@[expose] public section

/-!
# Closing the concrete coverage premises

The conditional moment bounds, tables of integer numerators, large
occupancy tail, and maximum over users are connected here. All results
are for 32,610,000 adaptive signing queries per key.
-/
open leanSphincs.MultiUser.Cover
noncomputable section
namespace Graft
open Lane Second
set_option exponentiation.threshold 1024

def CoverageBudget (p : Profile) (K : ℕ) : Prop :=
  maxCover p 1 32610000 ≤ ENNReal.ofReal ((1000000000000000000:ℝ)/2^200) ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 2^40 →
      maxCover p n 32610000 ≤ ENNReal.ofReal ((K:ℝ)/2^200)

private theorem conclude {p : Profile} [Nonempty (Word p)] {P : Lane.Input}
    {L m K : ℕ} {u v : ℕ → ℕ} (h : P.Verified p) (hl : L ≤ 92) (hm : m ≤ 92)
    (hu : ∀ s ≤ L, P.firstNum s = u s) (hv : ∀ s ≤ m, P.jointNum s = v s)
    (hk : checkBudget p.h L m K u v = true) : CoverageBudget p K := by
  refine level_cover p L m K u v ?_ ?_ hk
  · intro s hs
    rw [← hu s hs]
    exact h.first_bound (hs.trans hl)
  · intro s hs
    rw [← hv s hs]
    exact h.joint_bound (hs.trans hm)

/-- GRAFT-ETH-Verify -/
theorem coverage_v1 : CoverageBudget v1 116000000000000000000000000 := by
  let _ := Local.inhabited_word v1
  exact conclude tested_v1 (by decide : 70 ≤ 92) (by decide : 44 ≤ 92)
    first_v1_checked joint_v1_checked budget_v1

/-- GRAFT-ETH-Short -/
theorem coverage_short143 : CoverageBudget short143 116000000000000000000000000 := by
  let _ := Local.inhabited_word short143
  exact conclude tested_short143 (by decide : 57 ≤ 92) (by decide : 23 ≤ 92)
    first_short143_checked joint_short143_checked budget_short143

/-- GRAFT-ETH-Steady -/
theorem coverage_steady : CoverageBudget steady 630000000000000000000000 := by
  let _ := Local.inhabited_word steady
  exact conclude tested_steady (by decide : 92 ≤ 92) (by decide : 42 ≤ 92)
    first_steady_checked joint_steady_checked budget_steady

end Graft
end

