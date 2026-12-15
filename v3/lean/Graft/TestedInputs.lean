module
public import Graft.RowTests
public import Graft.Inputs
public import Graft.LocalProof
@[expose] public section

/-! # Checked inputs for the GP5 profiles -/
namespace Graft.Lane
open Graft.Local Graft.PathMean
set_option maxRecDepth 35000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1024

private theorem table_eq (P : Input) (p : Profile) (hl : P.L = p.L)
    (hn : P.words = Local.n p) :
    P.table = tableFrom p P.one P.pair := by
  simp only [Input.table,Input.den,Input.t,tableFrom,Local.den,hl,hn]

private theorem rows_p61 : inputP61.rowsTest = true := by decide +kernel
private theorem roots_p61 : inputP61.rootsTest = true := by decide +kernel

theorem tested_p61 : inputP61.Verified p61 := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,
    Input.rows_fit rows_p61,Input.roots_fit roots_p61⟩
  rw [table_eq inputP61 p61 rfl (by decide +kernel)]
  exact law_p61

private theorem rows_p62 : inputP62.rowsTest = true := by decide +kernel
private theorem roots_p62 : inputP62.rootsTest = true := by decide +kernel

theorem tested_p62 : inputP62.Verified p62 := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,
    Input.rows_fit rows_p62,Input.roots_fit roots_p62⟩
  rw [table_eq inputP62 p62 rfl (by decide +kernel)]
  exact law_p62

private theorem rows_p63 : inputP63.rowsTest = true := by decide +kernel
private theorem roots_p63 : inputP63.rootsTest = true := by decide +kernel

theorem tested_p63 : inputP63.Verified p63 := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,
    Input.rows_fit rows_p63,Input.roots_fit roots_p63⟩
  rw [table_eq inputP63 p63 rfl (by decide +kernel)]
  exact law_p63

private theorem rows_p64 : inputP64.rowsTest = true := by decide +kernel
private theorem roots_p64 : inputP64.rootsTest = true := by decide +kernel

theorem tested_p64 : inputP64.Verified p64 := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,
    Input.rows_fit rows_p64,Input.roots_fit roots_p64⟩
  rw [table_eq inputP64 p64 rfl (by decide +kernel)]
  exact law_p64

private theorem rows_p65 : inputP65.rowsTest = true := by decide +kernel
private theorem roots_p65 : inputP65.rootsTest = true := by decide +kernel

theorem tested_p65 : inputP65.Verified p65 := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,
    Input.rows_fit rows_p65,Input.roots_fit roots_p65⟩
  rw [table_eq inputP65 p65 rfl (by decide +kernel)]
  exact law_p65

private theorem rows_p67 : inputP67.rowsTest = true := by decide +kernel
private theorem roots_p67 : inputP67.rootsTest = true := by decide +kernel

theorem tested_p67 : inputP67.Verified p67 := by
  refine ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,
    Input.rows_fit rows_p67,Input.roots_fit roots_p67⟩
  rw [table_eq inputP67 p67 rfl (by decide +kernel)]
  exact law_p67

end Graft.Lane
end
