module

public import SquareFold.WideArc9Q7

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q8_22 : row 8 22 = true := by
  apply slice 8 22 <;> decide +kernel

private theorem q8_23 : row 8 23 = true := by
  apply slice 8 23 <;> decide +kernel

private theorem q8_24 : row 8 24 = true := by
  apply slice 8 24 <;> decide +kernel

private theorem q8_25 : row 8 25 = true := by
  apply slice 8 25 <;> decide +kernel

private theorem q8_26 : row 8 26 = true := by decide +kernel

private theorem q8_27 : row 8 27 = true := by decide +kernel

private theorem q8_28 : row 8 28 = true := by decide +kernel

private theorem q8_29 : row 8 29 = true := by decide +kernel

private theorem q8_30 : row 8 30 = true := by decide +kernel

theorem q8 : Sparse.segment (wideArcCut 31) 43 43 43 61 8 8 := by
  exact splitRow 8 q8_22 q8_23 q8_24 q8_25 q8_26 q8_27 q8_28 q8_29 q8_30

end SquareFold.Middle.WideArcScan
