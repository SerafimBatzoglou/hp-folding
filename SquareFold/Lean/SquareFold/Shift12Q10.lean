module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12Q9

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r12_10_24 : row12 10 24 = true := by decide +kernel

private theorem r12_10_25 : row12 10 25 = true := by decide +kernel

private theorem r12_10_26 : row12 10 26 = true := by decide +kernel

private theorem r12_10_27 : row12 10 27 = true := by decide +kernel

private theorem r12_10_28 : row12 10 28 = true := by decide +kernel

private theorem r12_10_29 : row12 10 29 = true := by decide +kernel

private theorem r12_10_30 : row12 10 30 = true := by decide +kernel

theorem r12_10 : Sparse.segment (offsetCuts 34) 47 48 47 67 10 10 := by
  refine split12 10
    r12_10_24 r12_10_25 r12_10_26 r12_10_27 r12_10_28 r12_10_29 r12_10_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
