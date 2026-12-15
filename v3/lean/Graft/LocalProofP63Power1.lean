module
public import Graft.LocalCheck
@[expose] public section
namespace Graft.Local
open PathMean Pack
set_option maxRecDepth 44000
set_option maxHeartbeats 34000000

theorem checked_p63_one : check p63 1 5 (alone oneP63) = true := by decide +kernel

private theorem pair_1_0 : check p63 1 0 (pairP63 1 0) = true := by decide +kernel
private theorem pair_1_1 : check p63 1 1 (pairP63 1 1) = true := by decide +kernel
private theorem pair_1_2 : check p63 1 2 (pairP63 1 2) = true := by decide +kernel
private theorem pair_1_3 : check p63 1 3 (pairP63 1 3) = true := by decide +kernel
private theorem pair_1_4 : check p63 1 4 (pairP63 1 4) = true := by decide +kernel

theorem checked_p63_1 (d : ℕ) (hd : d < 5) :
    check p63 1 d (pairP63 1 d) = true := by
  interval_cases d
  · exact pair_1_0
  · exact pair_1_1
  · exact pair_1_2
  · exact pair_1_3
  · exact pair_1_4

end Graft.Local
end
