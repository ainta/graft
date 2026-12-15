module
public import Graft.LocalProofP64Power2

@[expose] public section

namespace Graft.Local
open PathMean

theorem law_p64 : LocalLaw p64 tableP64 8 8 := by
  refine Pack.law oneP64 pairP64 checked_p64_one ?_
  intro k d hk hd
  rcases hk with rfl|rfl
  · exact checked_p64_1 d hd
  · exact checked_p64_2 d hd

end Graft.Local
end
