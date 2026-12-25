module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12Q16

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r12_17_24 : row12 17 24 = true := by
  apply slice12 17 24 40 <;> decide +kernel

private theorem r12_17_25 : row12 17 25 = true := by
  apply slice12 17 25 40 <;> decide +kernel

private theorem r12_17_26 : row12 17 26 = true := by
  apply slice12 17 26 41 <;> decide +kernel

private theorem r12_17_27 : row12 17 27 = true := by
  apply slice12 17 27 41 <;> decide +kernel

private theorem r12_17_28 : row12 17 28 = true := by decide +kernel

private theorem r12_17_29 : row12 17 29 = true := by decide +kernel

private theorem r12_17_30 : row12 17 30 = true := by decide +kernel

theorem r12_17 : Sparse.segment (offsetCuts 34) 47 48 47 67 17 17 := by
  refine split12 17
    r12_17_24 r12_17_25 r12_17_26 r12_17_27 r12_17_28 r12_17_29 r12_17_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
