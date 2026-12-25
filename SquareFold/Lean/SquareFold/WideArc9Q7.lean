module

public import SquareFold.WideArc9Low

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q7_22 : row 7 22 = true := by
  apply slice 7 22 <;> decide +kernel

private theorem q7_23 : row 7 23 = true := by
  apply slice 7 23 <;> decide +kernel

private theorem q7_24 : row 7 24 = true := by
  apply slice 7 24 <;> decide +kernel

private theorem q7_25 : row 7 25 = true := by
  apply slice 7 25 <;> decide +kernel

private theorem q7_26 : row 7 26 = true := by decide +kernel

private theorem q7_27 : row 7 27 = true := by decide +kernel

private theorem q7_28 : row 7 28 = true := by decide +kernel

private theorem q7_29 : row 7 29 = true := by decide +kernel

private theorem q7_30 : row 7 30 = true := by decide +kernel

theorem q7 : Sparse.segment (wideArcCut 31) 43 43 43 61 7 7 := by
  exact splitRow 7 q7_22 q7_23 q7_24 q7_25 q7_26 q7_27 q7_28 q7_29 q7_30

end SquareFold.Middle.WideArcScan
