module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12Q12

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r12_13_24 : row12 13 24 = true := by
  apply slice12 13 24 40 <;> decide +kernel

private theorem r12_13_25 : row12 13 25 = true := by
  apply slice12 13 25 40 <;> decide +kernel

private theorem r12_13_26 : row12 13 26 = true := by
  apply slice12 13 26 41 <;> decide +kernel

private theorem r12_13_27 : row12 13 27 = true := by
  apply slice12 13 27 41 <;> decide +kernel

private theorem r12_13_28 : row12 13 28 = true := by decide +kernel

private theorem r12_13_29 : row12 13 29 = true := by decide +kernel

private theorem r12_13_30 : row12 13 30 = true := by decide +kernel

theorem r12_13 : Sparse.segment (offsetCuts 34) 47 48 47 67 13 13 := by
  refine split12 13
    r12_13_24 r12_13_25 r12_13_26 r12_13_27 r12_13_28 r12_13_29 r12_13_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
