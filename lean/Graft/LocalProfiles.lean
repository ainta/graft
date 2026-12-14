module
public import Graft.LocalBounds

@[expose] public section

/-! Concrete checks of the terminal-guard and coefficient-size conditions. -/

namespace Graft.Local
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

instance small_v1 : SmallGrid v1 where
  guard := by decide +kernel
  box := by decide +kernel
  total := by rw [← List.sum_ofFn]; decide +kernel
  weight := by decide +kernel
  words := by decide +kernel
  fits := by decide +kernel

instance small_short143 : SmallGrid short143 where
  guard := by decide +kernel
  box := by decide +kernel
  total := by rw [← List.sum_ofFn]; decide +kernel
  weight := by decide +kernel
  words := by decide +kernel
  fits := by decide +kernel

instance small_steady : SmallGrid steady where
  guard := by decide +kernel
  box := by decide +kernel
  total := by rw [← List.sum_ofFn]; decide +kernel
  weight := by decide +kernel
  words := by decide +kernel
  fits := by decide +kernel

end Graft.Local
end
