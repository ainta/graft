module
public import Graft.LocalProofV1Power1

@[expose] public section

/-! Kernel checks for the power-2 rows of v1 through eight visits. -/

namespace Graft.Local
open PathMean Pack

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private theorem pair_2_0 : check v1 2 0 (pairV1 2 0) = true := by
  decide +kernel

private theorem pair_2_1 : check v1 2 1 (pairV1 2 1) = true := by
  decide +kernel

private theorem pair_2_2 : check v1 2 2 (pairV1 2 2) = true := by
  decide +kernel

private theorem pair_2_3 : check v1 2 3 (pairV1 2 3) = true := by
  decide +kernel

private theorem pair_2_4 : check v1 2 4 (pairV1 2 4) = true := by
  decide +kernel

private theorem pair_2_5 : check v1 2 5 (pairV1 2 5) = true := by
  decide +kernel

theorem checked_v1_2 (d : ℕ) (hd : d < 6) :
    check v1 2 d (pairV1 2 d) = true := by
  interval_cases d
  · exact pair_2_0
  · exact pair_2_1
  · exact pair_2_2
  · exact pair_2_3
  · exact pair_2_4
  · exact pair_2_5

end Graft.Local
end
