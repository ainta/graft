module
public import Graft.LocalProofP61Power2

@[expose] public section

namespace Graft.Local
open PathMean

theorem law_p61 : LocalLaw p61 tableP61 8 8 := by
  refine Pack.law oneP61 pairP61 checked_p61_one ?_
  intro k d hk hd
  rcases hk with rfl|rfl
  · exact checked_p61_1 d hd
  · exact checked_p61_2 d hd

end Graft.Local
end
