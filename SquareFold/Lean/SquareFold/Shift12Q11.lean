module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12Q10

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r12_11_24 : row12 11 24 = true := by
  apply slice12 11 24 40 <;> decide +kernel

private theorem r12_11_25 : row12 11 25 = true := by
  apply slice12 11 25 40 <;> decide +kernel

private theorem r12_11_26 : row12 11 26 = true := by
  apply slice12 11 26 41 <;> decide +kernel

private theorem r12_11_27 : row12 11 27 = true := by
  apply slice12 11 27 41 <;> decide +kernel

private theorem r12_11_28 : row12 11 28 = true := by decide +kernel

private theorem r12_11_29 : row12 11 29 = true := by decide +kernel

private theorem r12_11_30 : row12 11 30 = true := by decide +kernel

theorem r12_11 : Sparse.segment (offsetCuts 34) 47 48 47 67 11 11 := by
  refine split12 11
    r12_11_24 r12_11_25 r12_11_26 r12_11_27 r12_11_28 r12_11_29 r12_11_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
