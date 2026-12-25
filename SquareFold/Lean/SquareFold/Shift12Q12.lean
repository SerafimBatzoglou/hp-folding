module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12Q11

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r12_12_24 : row12 12 24 = true := by
  apply slice12 12 24 40 <;> decide +kernel

private theorem r12_12_25 : row12 12 25 = true := by
  apply slice12 12 25 40 <;> decide +kernel

private theorem r12_12_26 : row12 12 26 = true := by
  apply slice12 12 26 41 <;> decide +kernel

private theorem r12_12_27 : row12 12 27 = true := by
  apply slice12 12 27 41 <;> decide +kernel

private theorem r12_12_28 : row12 12 28 = true := by decide +kernel

private theorem r12_12_29 : row12 12 29 = true := by decide +kernel

private theorem r12_12_30 : row12 12 30 = true := by decide +kernel

theorem r12_12 : Sparse.segment (offsetCuts 34) 47 48 47 67 12 12 := by
  refine split12 12
    r12_12_24 r12_12_25 r12_12_26 r12_12_27 r12_12_28 r12_12_29 r12_12_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
