module
public import Graft.Rank
public import Graft.MatchedProfiles

@[expose] public section

/-! Fixed-profile layout checks and upper bounds for the collision analysis. -/

namespace Graft

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

instance layout_short : Layout short := by constructor <;> decide +kernel

theorem sites_short : sites short ≤ 2^46 := by decide +kernel

instance layout_swift : Layout swift := by constructor <;> decide +kernel

theorem sites_swift : sites swift ≤ 2^46 := by decide +kernel

instance layout_verifyProfile : Layout verifyProfile := by constructor <;> decide +kernel

theorem sites_verifyProfile : sites verifyProfile ≤ 2^46 := by decide +kernel

instance layout_strong : Layout strong := by constructor <;> decide +kernel

theorem sites_strong : sites strong ≤ 2^46 := by decide +kernel

instance layout_p61 : Layout p61 := by constructor <;> decide +kernel

theorem sites_p61 : sites p61 ≤ 2^46 := by decide +kernel

instance layout_p62 : Layout p62 := by constructor <;> decide +kernel

theorem sites_p62 : sites p62 ≤ 2^46 := by decide +kernel

instance layout_p63 : Layout p63 := by constructor <;> decide +kernel

theorem sites_p63 : sites p63 ≤ 2^46 := by decide +kernel

instance layout_p64 : Layout p64 := by constructor <;> decide +kernel

theorem sites_p64 : sites p64 ≤ 2^46 := by decide +kernel

instance layout_p65 : Layout p65 := by constructor <;> decide +kernel

theorem sites_p65 : sites p65 ≤ 2^46 := by decide +kernel

instance layout_p67 : Layout p67 := by constructor <;> decide +kernel

theorem sites_p67 : sites p67 ≤ 2^46 := by decide +kernel

end Graft
end
