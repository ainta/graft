module
public import Graft.LocalProofV1Power2

@[expose] public section

namespace Graft.Local
open PathMean

theorem law_v1 : LocalLaw v1 tableV1 8 8 := by
  refine Pack.law oneV1 pairV1 checked_v1_one ?_
  intro k d hk hd
  rcases hk with rfl|rfl
  · exact checked_v1_1 d hd
  · exact checked_v1_2 d hd

end Graft.Local
end
