module
public import Graft.LocalCheck

@[expose] public section

/-! Kernel checks for all valid rows of the steady profile through eight visits. -/

namespace Graft.Local
open PathMean Pack

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private theorem singles : check steady 1 5 (alone oneSteady) = true := by
  decide +kernel

private theorem pair_1_0 : check steady 1 0 (pairSteady 1 0) = true := by
  decide +kernel

private theorem pair_1_1 : check steady 1 1 (pairSteady 1 1) = true := by
  decide +kernel

private theorem pair_1_2 : check steady 1 2 (pairSteady 1 2) = true := by
  decide +kernel

private theorem pair_1_3 : check steady 1 3 (pairSteady 1 3) = true := by
  decide +kernel

private theorem pair_1_4 : check steady 1 4 (pairSteady 1 4) = true := by
  decide +kernel

private theorem pair_2_0 : check steady 2 0 (pairSteady 2 0) = true := by
  decide +kernel

private theorem pair_2_1 : check steady 2 1 (pairSteady 2 1) = true := by
  decide +kernel

private theorem pair_2_2 : check steady 2 2 (pairSteady 2 2) = true := by
  decide +kernel

private theorem pair_2_3 : check steady 2 3 (pairSteady 2 3) = true := by
  decide +kernel

private theorem pair_2_4 : check steady 2 4 (pairSteady 2 4) = true := by
  decide +kernel

theorem law_steady : LocalLaw steady tableSteady 8 8 := by
  refine Pack.law oneSteady pairSteady singles ?_
  intro k d hk hd
  change d < 5 at hd
  rcases hk with rfl|rfl
  · interval_cases d
    · exact pair_1_0
    · exact pair_1_1
    · exact pair_1_2
    · exact pair_1_3
    · exact pair_1_4
  · interval_cases d
    · exact pair_2_0
    · exact pair_2_1
    · exact pair_2_2
    · exact pair_2_3
    · exact pair_2_4

end Graft.Local
end
