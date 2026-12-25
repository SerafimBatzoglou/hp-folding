module

public import SquareFold.WideArc9Q10

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q11_22 : row 11 22 = true := by
  apply slice 11 22 <;> decide +kernel

private theorem q11_23 : row 11 23 = true := by
  apply slice 11 23 <;> decide +kernel

private theorem q11_24 : row 11 24 = true := by
  apply slice 11 24 <;> decide +kernel

private theorem q11_25 : row 11 25 = true := by
  apply slice 11 25 <;> decide +kernel

private theorem q11_26 : row 11 26 = true := by decide +kernel

private theorem q11_27 : row 11 27 = true := by decide +kernel

private theorem q11_28 : row 11 28 = true := by decide +kernel

private theorem q11_29 : row 11 29 = true := by decide +kernel

private theorem q11_30 : row 11 30 = true := by decide +kernel

theorem q11 : Sparse.segment (wideArcCut 31) 43 43 43 61 11 11 := by
  exact splitRow 11 q11_22 q11_23 q11_24 q11_25 q11_26 q11_27 q11_28 q11_29 q11_30

end SquareFold.Middle.WideArcScan
