module
public import Graft.WalletP72Power2
public import Graft.WalletP77Power2
public import Graft.WalletP71Power2

public import Graft.WalletLemmas
@[expose] public section

/-! Wallet instances in the Standard game. -/
noncomputable section
namespace Graft
open leanSphincs.Model ENNReal
open scoped Classical
set_option maxHeartbeats 24000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 1024

namespace Local
open PathMean
theorem law_p72 : LocalLaw p72 (tableFrom p72 oneP62 pairP62) 8 8 := by
  refine Pack.law oneP62 pairP62 checked_p72_one ?_
  intro k d hk hd
  rcases hk with rfl|rfl
  · exact checked_p72_1 d hd
  · exact checked_p72_2 d hd

end Local
namespace Lane
open Graft.Local Graft.PathMean
private theorem wallet_table_eq (P : Input) (p : Profile) (hl : P.L = p.L)
    (hn : P.words = Local.n p) :
    P.table = tableFrom p P.one P.pair := by
  simp only [Input.table,Input.den,Input.t,tableFrom,Local.den,hl,hn]

private theorem rows_p72 : inputP62.rowsTest = true := by decide +kernel
private theorem roots_p72 : inputP62.rootsTest = true := by decide +kernel

theorem tested_p72 : inputP62.Verified p72 := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,
    Input.rows_fit rows_p72,Input.roots_fit roots_p72⟩
  rw [wallet_table_eq inputP62 p72 rfl (by decide +kernel)]
  exact law_p72

end Lane

namespace Local
open PathMean
theorem law_p77 : LocalLaw p77 (tableFrom p77 oneP67 pairP67) 8 8 := by
  refine Pack.law oneP67 pairP67 checked_p77_one ?_
  intro k d hk hd
  rcases hk with rfl|rfl
  · exact checked_p77_1 d hd
  · exact checked_p77_2 d hd

end Local
namespace Lane
open Graft.Local Graft.PathMean
private theorem rows_p77 : inputP67.rowsTest = true := by decide +kernel
private theorem roots_p77 : inputP67.rootsTest = true := by decide +kernel

theorem tested_p77 : inputP67.Verified p77 := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,
    Input.rows_fit rows_p77,Input.roots_fit roots_p77⟩
  rw [wallet_table_eq inputP67 p77 rfl (by decide +kernel)]
  exact law_p77

end Lane

namespace Local
open PathMean
theorem law_p71 : LocalLaw p71 (tableFrom p71 oneP61 pairP61) 8 8 := by
  refine Pack.law oneP61 pairP61 checked_p71_one ?_
  intro k d hk hd
  rcases hk with rfl|rfl
  · exact checked_p71_1 d hd
  · exact checked_p71_2 d hd

end Local
namespace Lane
open Graft.Local Graft.PathMean
private theorem rows_p71 : inputP61.rowsTest = true := by decide +kernel
private theorem roots_p71 : inputP61.rootsTest = true := by decide +kernel

theorem tested_p71 : inputP61.Verified p71 := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,
    Input.rows_fit rows_p71,Input.roots_fit roots_p71⟩
  rw [wallet_table_eq inputP61 p71 rfl (by decide +kernel)]
  exact law_p71

end Lane

end Graft
end
end
