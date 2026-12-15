module
public import Graft.LocalCheck
@[expose] public section
namespace Graft.Local
open PathMean Pack
set_option maxRecDepth 44000
set_option maxHeartbeats 34000000

theorem checked_p61_one : check p61 1 6 (alone oneP61) = true := by decide +kernel

private theorem pair_1_0 : check p61 1 0 (pairP61 1 0) = true := by decide +kernel
private theorem pair_1_1 : check p61 1 1 (pairP61 1 1) = true := by decide +kernel
private theorem pair_1_2 : check p61 1 2 (pairP61 1 2) = true := by decide +kernel
private theorem pair_1_3 : check p61 1 3 (pairP61 1 3) = true := by decide +kernel
private theorem pair_1_4 : check p61 1 4 (pairP61 1 4) = true := by decide +kernel
private theorem pair_1_5 : check p61 1 5 (pairP61 1 5) = true := by decide +kernel

theorem checked_p61_1 (d : ℕ) (hd : d < 6) :
    check p61 1 d (pairP61 1 d) = true := by
  interval_cases d
  · exact pair_1_0
  · exact pair_1_1
  · exact pair_1_2
  · exact pair_1_3
  · exact pair_1_4
  · exact pair_1_5

end Graft.Local
end
