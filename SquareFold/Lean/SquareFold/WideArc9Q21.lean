module

public import SquareFold.WideArc9Q20

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q21_22 : row 21 22 = true := by
  apply slice 21 22 <;> decide +kernel

private theorem q21_23 : row 21 23 = true := by
  apply slice 21 23 <;> decide +kernel

private theorem q21_24 : row 21 24 = true := by
  apply slice 21 24 <;> decide +kernel

private theorem q21_25 : row 21 25 = true := by
  apply slice 21 25 <;> decide +kernel

private theorem q21_26 : row 21 26 = true := by decide +kernel

private theorem q21_27 : row 21 27 = true := by decide +kernel

private theorem q21_28 : row 21 28 = true := by decide +kernel

private theorem q21_29 : row 21 29 = true := by decide +kernel

private theorem q21_30 : row 21 30 = true := by decide +kernel

theorem q21 : Sparse.segment (wideArcCut 31) 43 43 43 61 21 21 := by
  exact splitRow 21 q21_22 q21_23 q21_24 q21_25 q21_26 q21_27 q21_28 q21_29 q21_30

end SquareFold.Middle.WideArcScan
