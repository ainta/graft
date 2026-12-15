module
public import Graft.LocalProofP61Power1
@[expose] public section
namespace Graft.Local
open PathMean Pack
set_option maxRecDepth 44000
set_option maxHeartbeats 34000000

private theorem pair_2_0 : check p61 2 0 (pairP61 2 0) = true := by decide +kernel
private theorem pair_2_1 : check p61 2 1 (pairP61 2 1) = true := by decide +kernel
private theorem pair_2_2 : check p61 2 2 (pairP61 2 2) = true := by decide +kernel
private theorem pair_2_3 : check p61 2 3 (pairP61 2 3) = true := by decide +kernel
private theorem pair_2_4 : check p61 2 4 (pairP61 2 4) = true := by decide +kernel
private theorem pair_2_5 : check p61 2 5 (pairP61 2 5) = true := by decide +kernel

theorem checked_p61_2 (d : ℕ) (hd : d < 6) :
    check p61 2 d (pairP61 2 d) = true := by
  interval_cases d
  · exact pair_2_0
  · exact pair_2_1
  · exact pair_2_2
  · exact pair_2_3
  · exact pair_2_4
  · exact pair_2_5

end Graft.Local
end
