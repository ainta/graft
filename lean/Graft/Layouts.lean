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

instance layout_short143 : Layout short143 := by constructor <;> decide +kernel

theorem sites_short143 : sites short143 ≤ 2^46 := by decide +kernel

instance layout_swift143 : Layout swift143 := by constructor <;> decide +kernel

theorem sites_swift143 : sites swift143 ≤ 2^46 := by decide +kernel

instance layout_v1 : Layout v1 := by constructor <;> decide +kernel

theorem sites_v1 : sites v1 ≤ 2^46 := by decide +kernel

instance layout_v2 : Layout v2 := by constructor <;> decide +kernel

theorem sites_v2 : sites v2 ≤ 2^46 := by decide +kernel

instance layout_v3 : Layout v3 := by constructor <;> decide +kernel

theorem sites_v3 : sites v3 ≤ 2^46 := by decide +kernel

instance layout_steady : Layout steady := by constructor <;> decide +kernel

theorem sites_steady : sites steady ≤ 2^46 := by decide +kernel

end Graft
end
