module
public import Graft.LocalProofP67Power2

@[expose] public section

namespace Graft.Local
open PathMean

theorem law_p67 : LocalLaw p67 tableP67 8 8 := by
  refine Pack.law oneP67 pairP67 checked_p67_one ?_
  intro k d hk hd
  rcases hk with rfl|rfl
  · exact checked_p67_1 d hd
  · exact checked_p67_2 d hd

end Graft.Local
end
