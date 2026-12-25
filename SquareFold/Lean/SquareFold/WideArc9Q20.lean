module

public import SquareFold.WideArc9Q19

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q20_22 : row 20 22 = true := by
  apply slice 20 22 <;> decide +kernel

private theorem q20_23 : row 20 23 = true := by
  apply slice 20 23 <;> decide +kernel

private theorem q20_24 : row 20 24 = true := by
  apply slice 20 24 <;> decide +kernel

private theorem q20_25 : row 20 25 = true := by
  apply slice 20 25 <;> decide +kernel

private theorem q20_26 : row 20 26 = true := by decide +kernel

private theorem q20_27 : row 20 27 = true := by decide +kernel

private theorem q20_28 : row 20 28 = true := by decide +kernel

private theorem q20_29 : row 20 29 = true := by decide +kernel

private theorem q20_30 : row 20 30 = true := by decide +kernel

theorem q20 : Sparse.segment (wideArcCut 31) 43 43 43 61 20 20 := by
  exact splitRow 20 q20_22 q20_23 q20_24 q20_25 q20_26 q20_27 q20_28 q20_29 q20_30

end SquareFold.Middle.WideArcScan
