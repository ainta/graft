module
public import Graft.LocalProofP62Power1
@[expose] public section
namespace Graft.Local
open PathMean Pack
set_option maxRecDepth 44000
set_option maxHeartbeats 34000000

private theorem pair_2_0 : check p62 2 0 (pairP62 2 0) = true := by decide +kernel
private theorem pair_2_1 : check p62 2 1 (pairP62 2 1) = true := by decide +kernel
private theorem pair_2_2 : check p62 2 2 (pairP62 2 2) = true := by decide +kernel
private theorem pair_2_3 : check p62 2 3 (pairP62 2 3) = true := by decide +kernel

theorem checked_p62_2 (d : ℕ) (hd : d < 4) :
    check p62 2 d (pairP62 2 d) = true := by
  interval_cases d
  · exact pair_2_0
  · exact pair_2_1
  · exact pair_2_2
  · exact pair_2_3

end Graft.Local
end
