module
public import Graft.LocalProofP65Power2

@[expose] public section

namespace Graft.Local
open PathMean

theorem law_p65 : LocalLaw p65 tableP65 8 8 := by
  refine Pack.law oneP65 pairP65 checked_p65_one ?_
  intro k d hk hd
  rcases hk with rfl|rfl
  · exact checked_p65_1 d hd
  · exact checked_p65_2 d hd

end Graft.Local
end
