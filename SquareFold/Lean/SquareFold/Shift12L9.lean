module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12L8

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem l12_9_24 : rowL 9 24 = true := by decide +kernel

private theorem l12_9_25 : rowL 9 25 = true := by decide +kernel

private theorem l12_9_26 : rowL 9 26 = true := by decide +kernel

private theorem l12_9_27 : rowL 9 27 = true := by decide +kernel

private theorem l12_9_28 : rowL 9 28 = true := by decide +kernel

private theorem l12_9_29 : rowL 9 29 = true := by decide +kernel

private theorem l12_9_30 : rowL 9 30 = true := by decide +kernel

theorem l12_9 : Sparse.segment (offsetCuts 34) 47 47 48 67 9 9 := by
  refine splitL 9
    l12_9_24 l12_9_25 l12_9_26 l12_9_27 l12_9_28 l12_9_29 l12_9_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
