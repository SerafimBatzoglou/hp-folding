module

public import SquareFold.WideArc9Q18

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q19_22 : row 19 22 = true := by
  apply slice 19 22 <;> decide +kernel

private theorem q19_23 : row 19 23 = true := by
  apply slice 19 23 <;> decide +kernel

private theorem q19_24 : row 19 24 = true := by
  apply slice 19 24 <;> decide +kernel

private theorem q19_25 : row 19 25 = true := by
  apply slice 19 25 <;> decide +kernel

private theorem q19_26 : row 19 26 = true := by decide +kernel

private theorem q19_27 : row 19 27 = true := by decide +kernel

private theorem q19_28 : row 19 28 = true := by decide +kernel

private theorem q19_29 : row 19 29 = true := by decide +kernel

private theorem q19_30 : row 19 30 = true := by decide +kernel

theorem q19 : Sparse.segment (wideArcCut 31) 43 43 43 61 19 19 := by
  exact splitRow 19 q19_22 q19_23 q19_24 q19_25 q19_26 q19_27 q19_28 q19_29 q19_30

end SquareFold.Middle.WideArcScan
