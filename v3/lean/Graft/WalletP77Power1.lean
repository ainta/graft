module
public import Graft.WalletSetup
@[expose] public section
namespace Graft.Local
open PathMean Pack
set_option maxRecDepth 44000
set_option maxHeartbeats 34000000

theorem checked_p77_one : check p77 1 5 (alone oneP67) = true := by decide +kernel

private theorem pair_1_0 : check p77 1 0 (pairP67 1 0) = true := by decide +kernel
private theorem pair_1_1 : check p77 1 1 (pairP67 1 1) = true := by decide +kernel
private theorem pair_1_2 : check p77 1 2 (pairP67 1 2) = true := by decide +kernel
private theorem pair_1_3 : check p77 1 3 (pairP67 1 3) = true := by decide +kernel
private theorem pair_1_4 : check p77 1 4 (pairP67 1 4) = true := by decide +kernel

theorem checked_p77_1 (d : ℕ) (hd : d < 5) :
    check p77 1 d (pairP67 1 d) = true := by
  interval_cases d
  · exact pair_1_0
  · exact pair_1_1
  · exact pair_1_2
  · exact pair_1_3
  · exact pair_1_4

end Graft.Local
end
