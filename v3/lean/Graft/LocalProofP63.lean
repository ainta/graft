module
public import Graft.LocalProofP63Power2

@[expose] public section

namespace Graft.Local
open PathMean

theorem law_p63 : LocalLaw p63 tableP63 8 8 := by
  refine Pack.law oneP63 pairP63 checked_p63_one ?_
  intro k d hk hd
  rcases hk with rfl|rfl
  · exact checked_p63_1 d hd
  · exact checked_p63_2 d hd

end Graft.Local
end
