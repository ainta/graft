module
public import Graft.LocalProofShort143Power1

@[expose] public section

/-! Kernel checks for the power-2 rows of short143 through eight visits. -/

namespace Graft.Local
open PathMean Pack

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private theorem pair_2_0 : check short143 2 0 (pairShort143 2 0) = true := by
  decide +kernel

private theorem pair_2_1 : check short143 2 1 (pairShort143 2 1) = true := by
  decide +kernel

private theorem pair_2_2 : check short143 2 2 (pairShort143 2 2) = true := by
  decide +kernel

private theorem pair_2_3 : check short143 2 3 (pairShort143 2 3) = true := by
  decide +kernel

private theorem pair_2_4 : check short143 2 4 (pairShort143 2 4) = true := by
  decide +kernel

theorem checked_short143_2 (d : ℕ) (hd : d < 5) :
    check short143 2 d (pairShort143 2 d) = true := by
  interval_cases d
  · exact pair_2_0
  · exact pair_2_1
  · exact pair_2_2
  · exact pair_2_3
  · exact pair_2_4

end Graft.Local
end
