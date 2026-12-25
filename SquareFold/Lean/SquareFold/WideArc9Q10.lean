module

public import SquareFold.WideArc9Q9

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q10_22 : row 10 22 = true := by
  apply slice 10 22 <;> decide +kernel

private theorem q10_23 : row 10 23 = true := by
  apply slice 10 23 <;> decide +kernel

private theorem q10_24 : row 10 24 = true := by
  apply slice 10 24 <;> decide +kernel

private theorem q10_25 : row 10 25 = true := by
  apply slice 10 25 <;> decide +kernel

private theorem q10_26 : row 10 26 = true := by decide +kernel

private theorem q10_27 : row 10 27 = true := by decide +kernel

private theorem q10_28 : row 10 28 = true := by decide +kernel

private theorem q10_29 : row 10 29 = true := by decide +kernel

private theorem q10_30 : row 10 30 = true := by decide +kernel

theorem q10 : Sparse.segment (wideArcCut 31) 43 43 43 61 10 10 := by
  exact splitRow 10 q10_22 q10_23 q10_24 q10_25 q10_26 q10_27 q10_28 q10_29 q10_30

end SquareFold.Middle.WideArcScan
