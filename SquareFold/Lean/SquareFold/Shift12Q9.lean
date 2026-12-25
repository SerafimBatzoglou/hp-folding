module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12Low

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r12_9_24 : row12 9 24 = true := by decide +kernel

private theorem r12_9_25 : row12 9 25 = true := by decide +kernel

private theorem r12_9_26 : row12 9 26 = true := by decide +kernel

private theorem r12_9_27 : row12 9 27 = true := by decide +kernel

private theorem r12_9_28 : row12 9 28 = true := by decide +kernel

private theorem r12_9_29 : row12 9 29 = true := by decide +kernel

private theorem r12_9_30 : row12 9 30 = true := by decide +kernel

theorem r12_9 : Sparse.segment (offsetCuts 34) 47 48 47 67 9 9 := by
  refine split12 9
    r12_9_24 r12_9_25 r12_9_26 r12_9_27 r12_9_28 r12_9_29 r12_9_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
