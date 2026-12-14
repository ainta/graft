module
public import Graft.LocalCheck

@[expose] public section

/-! Kernel checks for the power-1 rows of short143 through eight visits. -/

namespace Graft.Local
open PathMean Pack

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

theorem checked_short143_one : check short143 1 5 (alone oneShort143) = true := by
  decide +kernel

private theorem pair_1_0 : check short143 1 0 (pairShort143 1 0) = true := by
  decide +kernel

private theorem pair_1_1 : check short143 1 1 (pairShort143 1 1) = true := by
  decide +kernel

private theorem pair_1_2 : check short143 1 2 (pairShort143 1 2) = true := by
  decide +kernel

private theorem pair_1_3 : check short143 1 3 (pairShort143 1 3) = true := by
  decide +kernel

private theorem pair_1_4 : check short143 1 4 (pairShort143 1 4) = true := by
  decide +kernel

theorem checked_short143_1 (d : ℕ) (hd : d < 5) :
    check short143 1 d (pairShort143 1 d) = true := by
  interval_cases d
  · exact pair_1_0
  · exact pair_1_1
  · exact pair_1_2
  · exact pair_1_3
  · exact pair_1_4

end Graft.Local
end
