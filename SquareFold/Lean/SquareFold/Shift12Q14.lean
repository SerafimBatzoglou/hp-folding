module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12Q13

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r12_14_24 : row12 14 24 = true := by
  apply slice12 14 24 40 <;> decide +kernel

private theorem r12_14_25 : row12 14 25 = true := by
  apply slice12 14 25 40 <;> decide +kernel

private theorem r12_14_26 : row12 14 26 = true := by
  apply slice12 14 26 41 <;> decide +kernel

private theorem r12_14_27 : row12 14 27 = true := by
  apply slice12 14 27 41 <;> decide +kernel

private theorem r12_14_28 : row12 14 28 = true := by decide +kernel

private theorem r12_14_29 : row12 14 29 = true := by decide +kernel

private theorem r12_14_30 : row12 14 30 = true := by decide +kernel

theorem r12_14 : Sparse.segment (offsetCuts 34) 47 48 47 67 14 14 := by
  refine split12 14
    r12_14_24 r12_14_25 r12_14_26 r12_14_27 r12_14_28 r12_14_29 r12_14_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
