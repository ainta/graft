module
public import Graft.LocalCheck
@[expose] public section
namespace Graft.Local
open PathMean Pack
set_option maxRecDepth 44000
set_option maxHeartbeats 34000000

theorem checked_p64_one : check p64 1 4 (alone oneP64) = true := by decide +kernel

private theorem pair_1_0 : check p64 1 0 (pairP64 1 0) = true := by decide +kernel
private theorem pair_1_1 : check p64 1 1 (pairP64 1 1) = true := by decide +kernel
private theorem pair_1_2 : check p64 1 2 (pairP64 1 2) = true := by decide +kernel
private theorem pair_1_3 : check p64 1 3 (pairP64 1 3) = true := by decide +kernel

theorem checked_p64_1 (d : ℕ) (hd : d < 4) :
    check p64 1 d (pairP64 1 d) = true := by
  interval_cases d
  · exact pair_1_0
  · exact pair_1_1
  · exact pair_1_2
  · exact pair_1_3

end Graft.Local
end
