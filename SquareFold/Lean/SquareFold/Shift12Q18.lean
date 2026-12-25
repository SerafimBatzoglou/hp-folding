module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12Q17

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r12_18_24 : row12 18 24 = true := by decide +kernel

private theorem r12_18_25 : row12 18 25 = true := by decide +kernel

private theorem r12_18_26 : row12 18 26 = true := by decide +kernel

private theorem r12_18_27 : row12 18 27 = true := by decide +kernel

private theorem r12_18_28 : row12 18 28 = true := by decide +kernel

private theorem r12_18_29 : row12 18 29 = true := by decide +kernel

private theorem r12_18_30 : row12 18 30 = true := by decide +kernel

theorem r12_18 : Sparse.segment (offsetCuts 34) 47 48 47 67 18 18 := by
  refine split12 18
    r12_18_24 r12_18_25 r12_18_26 r12_18_27 r12_18_28 r12_18_29 r12_18_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
