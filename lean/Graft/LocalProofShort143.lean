module
public import Graft.LocalProofShort143Power2

@[expose] public section

namespace Graft.Local
open PathMean

theorem law_short143 : LocalLaw short143 tableShort143 8 8 := by
  refine Pack.law oneShort143 pairShort143 checked_short143_one ?_
  intro k d hk hd
  rcases hk with rfl|rfl
  · exact checked_short143_1 d hd
  · exact checked_short143_2 d hd

end Graft.Local
end
