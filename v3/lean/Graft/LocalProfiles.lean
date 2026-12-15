module
public import Graft.LocalBounds

@[expose] public section

/-! Concrete checks of the terminal-guard and coefficient-size conditions. -/

namespace Graft.Local
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

instance small_p61 : SmallGrid p61 where
  guard := by decide +kernel
  box := by decide +kernel
  total := by rw [← List.sum_ofFn]; decide +kernel
  weight := by decide +kernel
  words := by decide +kernel
  fits := by decide +kernel

instance small_p62 : SmallGrid p62 where
  guard := by decide +kernel
  box := by decide +kernel
  total := by rw [← List.sum_ofFn]; decide +kernel
  weight := by decide +kernel
  words := by decide +kernel
  fits := by decide +kernel

instance small_p63 : SmallGrid p63 where
  guard := by decide +kernel
  box := by decide +kernel
  total := by rw [← List.sum_ofFn]; decide +kernel
  weight := by decide +kernel
  words := by decide +kernel
  fits := by decide +kernel

instance small_p64 : SmallGrid p64 where
  guard := by decide +kernel
  box := by decide +kernel
  total := by rw [← List.sum_ofFn]; decide +kernel
  weight := by decide +kernel
  words := by decide +kernel
  fits := by decide +kernel

instance small_p65 : SmallGrid p65 where
  guard := by decide +kernel
  box := by decide +kernel
  total := by rw [← List.sum_ofFn]; decide +kernel
  weight := by decide +kernel
  words := by decide +kernel
  fits := by decide +kernel

instance small_p67 : SmallGrid p67 where
  guard := by decide +kernel
  box := by decide +kernel
  total := by rw [← List.sum_ofFn]; decide +kernel
  weight := by decide +kernel
  words := by decide +kernel
  fits := by decide +kernel

end Graft.Local
end
