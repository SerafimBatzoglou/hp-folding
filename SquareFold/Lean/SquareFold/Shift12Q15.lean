module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12Q14

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r12_15_24 : row12 15 24 = true := by
  apply slice12 15 24 40 <;> decide +kernel

private theorem r12_15_25 : row12 15 25 = true := by
  apply slice12 15 25 40 <;> decide +kernel

private theorem r12_15_26 : row12 15 26 = true := by
  apply slice12 15 26 41 <;> decide +kernel

private theorem r12_15_27 : row12 15 27 = true := by
  apply slice12 15 27 41 <;> decide +kernel

private theorem r12_15_28 : row12 15 28 = true := by decide +kernel

private theorem r12_15_29 : row12 15 29 = true := by decide +kernel

private theorem r12_15_30 : row12 15 30 = true := by decide +kernel

theorem r12_15 : Sparse.segment (offsetCuts 34) 47 48 47 67 15 15 := by
  refine split12 15
    r12_15_24 r12_15_25 r12_15_26 r12_15_27 r12_15_28 r12_15_29 r12_15_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
