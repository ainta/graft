module
public import Graft.LevelBudget
public import Graft.LevelConstants
public import Graft.MatchedProfiles

@[expose] public section

/-! Exact single- and multi-user coverage budgets for the three sets of level bounds. -/

namespace Graft.Second
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

theorem budget_v1 :
    checkBudget v1.h 70 44 116000000000000000000000000 uV1 vV1 = true := by
  decide +kernel

theorem budget_short143 :
    checkBudget short143.h 57 23 116000000000000000000000000 uShort143 vShort143 = true := by
  decide +kernel

theorem budget_steady :
    checkBudget steady.h 92 42 630000000000000000000000 uSteady vSteady = true := by
  decide +kernel

end Graft.Second
end
