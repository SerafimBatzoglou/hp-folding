module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12L9

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem l12_10_24 : rowL 10 24 = true := by decide +kernel

private theorem l12_10_25 : rowL 10 25 = true := by decide +kernel

private theorem l12_10_26 : rowL 10 26 = true := by decide +kernel

private theorem l12_10_27 : rowL 10 27 = true := by decide +kernel

private theorem l12_10_28 : rowL 10 28 = true := by decide +kernel

private theorem l12_10_29 : rowL 10 29 = true := by decide +kernel

private theorem l12_10_30 : rowL 10 30 = true := by decide +kernel

theorem l12_10 : Sparse.segment (offsetCuts 34) 47 47 48 67 10 10 := by
  refine splitL 10
    l12_10_24 l12_10_25 l12_10_26 l12_10_27 l12_10_28 l12_10_29 l12_10_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
