module
public import Graft.RowTests
public import Graft.Inputs
public import Graft.LocalProof
@[expose] public section

/-! # Checked inputs for the three Ethereum profiles -/
namespace Graft.Lane
open Graft.Local Graft.PathMean
set_option maxRecDepth 35000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1024

private theorem table_eq (P : Input) (p : Profile) (hl : P.L = p.L)
    (hn : P.words = Local.n p) :
    P.table = tableFrom p P.one P.pair := by
  simp only [Input.table,Input.den,Input.t,tableFrom,Local.den,hl,hn]

private theorem rows_v1 : inputV1.rowsTest = true := by decide +kernel
private theorem roots_v1 : inputV1.rootsTest = true := by decide +kernel

theorem tested_v1 : inputV1.Verified v1 := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,
    Input.rows_fit rows_v1,Input.roots_fit roots_v1⟩
  rw [table_eq inputV1 v1 rfl (by decide +kernel)]
  exact law_v1

private theorem rows_short143 : inputShort143.rowsTest = true := by decide +kernel
private theorem roots_short143 : inputShort143.rootsTest = true := by decide +kernel

theorem tested_short143 : inputShort143.Verified short143 := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,
    Input.rows_fit rows_short143,Input.roots_fit roots_short143⟩
  rw [table_eq inputShort143 short143 rfl (by decide +kernel)]
  exact law_short143

private theorem rows_steady : inputSteady.rowsTest = true := by decide +kernel
private theorem roots_steady : inputSteady.rootsTest = true := by decide +kernel

theorem tested_steady : inputSteady.Verified steady := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,
    Input.rows_fit rows_steady,Input.roots_fit roots_steady⟩
  rw [table_eq inputSteady steady rfl (by decide +kernel)]
  exact law_steady

end Graft.Lane

