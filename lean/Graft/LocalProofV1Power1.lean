module
public import Graft.LocalCheck

@[expose] public section

/-! Kernel checks for the power-1 rows of v1 through eight visits. -/

namespace Graft.Local
open PathMean Pack

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

theorem checked_v1_one : check v1 1 6 (alone oneV1) = true := by
  decide +kernel

private theorem pair_1_0 : check v1 1 0 (pairV1 1 0) = true := by
  decide +kernel

private theorem pair_1_1 : check v1 1 1 (pairV1 1 1) = true := by
  decide +kernel

private theorem pair_1_2 : check v1 1 2 (pairV1 1 2) = true := by
  decide +kernel

private theorem pair_1_3 : check v1 1 3 (pairV1 1 3) = true := by
  decide +kernel

private theorem pair_1_4 : check v1 1 4 (pairV1 1 4) = true := by
  decide +kernel

private theorem pair_1_5 : check v1 1 5 (pairV1 1 5) = true := by
  decide +kernel

theorem checked_v1_1 (d : ℕ) (hd : d < 6) :
    check v1 1 d (pairV1 1 d) = true := by
  interval_cases d
  · exact pair_1_0
  · exact pair_1_1
  · exact pair_1_2
  · exact pair_1_3
  · exact pair_1_4
  · exact pair_1_5

end Graft.Local
end
