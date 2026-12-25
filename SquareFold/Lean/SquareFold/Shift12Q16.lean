module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12Q15

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r12_16_24 : row12 16 24 = true := by
  apply slice12 16 24 40 <;> decide +kernel

private theorem r12_16_25 : row12 16 25 = true := by
  apply slice12 16 25 40 <;> decide +kernel

private theorem r12_16_26 : row12 16 26 = true := by
  apply slice12 16 26 41 <;> decide +kernel

private theorem r12_16_27 : row12 16 27 = true := by
  apply slice12 16 27 41 <;> decide +kernel

private theorem r12_16_28 : row12 16 28 = true := by decide +kernel

private theorem r12_16_29 : row12 16 29 = true := by decide +kernel

private theorem r12_16_30 : row12 16 30 = true := by decide +kernel

theorem r12_16 : Sparse.segment (offsetCuts 34) 47 48 47 67 16 16 := by
  refine split12 16
    r12_16_24 r12_16_25 r12_16_26 r12_16_27 r12_16_28 r12_16_29 r12_16_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
