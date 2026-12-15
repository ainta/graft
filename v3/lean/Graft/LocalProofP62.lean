module
public import Graft.LocalProofP62Power2

@[expose] public section

namespace Graft.Local
open PathMean

theorem law_p62 : LocalLaw p62 tableP62 8 8 := by
  refine Pack.law oneP62 pairP62 checked_p62_one ?_
  intro k d hk hd
  rcases hk with rfl|rfl
  · exact checked_p62_1 d hd
  · exact checked_p62_2 d hd

end Graft.Local
end
