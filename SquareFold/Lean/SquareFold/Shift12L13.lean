module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12L12

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem l12_13_24 : rowL 13 24 = true := by
  apply sliceL 13 24 40 <;> decide +kernel

private theorem l12_13_25 : rowL 13 25 = true := by
  apply sliceL 13 25 40 <;> decide +kernel

private theorem l12_13_26 : rowL 13 26 = true := by
  apply sliceL 13 26 41 <;> decide +kernel

private theorem l12_13_27 : rowL 13 27 = true := by
  apply sliceL 13 27 41 <;> decide +kernel

private theorem l12_13_28 : rowL 13 28 = true := by decide +kernel

private theorem l12_13_29 : rowL 13 29 = true := by decide +kernel

private theorem l12_13_30 : rowL 13 30 = true := by decide +kernel

theorem l12_13 : Sparse.segment (offsetCuts 34) 47 47 48 67 13 13 := by
  refine splitL 13
    l12_13_24 l12_13_25 l12_13_26 l12_13_27 l12_13_28 l12_13_29 l12_13_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
