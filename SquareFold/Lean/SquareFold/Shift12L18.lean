module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12L17

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem l12_18_24 : rowL 18 24 = true := by decide +kernel

private theorem l12_18_25 : rowL 18 25 = true := by decide +kernel

private theorem l12_18_26 : rowL 18 26 = true := by decide +kernel

private theorem l12_18_27 : rowL 18 27 = true := by decide +kernel

private theorem l12_18_28 : rowL 18 28 = true := by decide +kernel

private theorem l12_18_29 : rowL 18 29 = true := by decide +kernel

private theorem l12_18_30 : rowL 18 30 = true := by decide +kernel

theorem l12_18 : Sparse.segment (offsetCuts 34) 47 47 48 67 18 18 := by
  refine splitL 18
    l12_18_24 l12_18_25 l12_18_26 l12_18_27 l12_18_28 l12_18_29 l12_18_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
