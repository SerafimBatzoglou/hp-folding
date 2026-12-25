module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12L11

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem l12_12_24 : rowL 12 24 = true := by
  apply sliceL 12 24 40 <;> decide +kernel

private theorem l12_12_25 : rowL 12 25 = true := by
  apply sliceL 12 25 40 <;> decide +kernel

private theorem l12_12_26 : rowL 12 26 = true := by
  apply sliceL 12 26 41 <;> decide +kernel

private theorem l12_12_27 : rowL 12 27 = true := by
  apply sliceL 12 27 41 <;> decide +kernel

private theorem l12_12_28 : rowL 12 28 = true := by decide +kernel

private theorem l12_12_29 : rowL 12 29 = true := by decide +kernel

private theorem l12_12_30 : rowL 12 30 = true := by decide +kernel

theorem l12_12 : Sparse.segment (offsetCuts 34) 47 47 48 67 12 12 := by
  refine splitL 12
    l12_12_24 l12_12_25 l12_12_26 l12_12_27 l12_12_28 l12_12_29 l12_12_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
