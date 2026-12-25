module

public import SquareFold.WideArc9Q8

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q9_22 : row 9 22 = true := by
  apply slice 9 22 <;> decide +kernel

private theorem q9_23 : row 9 23 = true := by
  apply slice 9 23 <;> decide +kernel

private theorem q9_24 : row 9 24 = true := by
  apply slice 9 24 <;> decide +kernel

private theorem q9_25 : row 9 25 = true := by
  apply slice 9 25 <;> decide +kernel

private theorem q9_26 : row 9 26 = true := by decide +kernel

private theorem q9_27 : row 9 27 = true := by decide +kernel

private theorem q9_28 : row 9 28 = true := by decide +kernel

private theorem q9_29 : row 9 29 = true := by decide +kernel

private theorem q9_30 : row 9 30 = true := by decide +kernel

theorem q9 : Sparse.segment (wideArcCut 31) 43 43 43 61 9 9 := by
  exact splitRow 9 q9_22 q9_23 q9_24 q9_25 q9_26 q9_27 q9_28 q9_29 q9_30

end SquareFold.Middle.WideArcScan
