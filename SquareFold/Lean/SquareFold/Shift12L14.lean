module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12L13

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem l12_14_24 : rowL 14 24 = true := by
  apply sliceL 14 24 40 <;> decide +kernel

private theorem l12_14_25 : rowL 14 25 = true := by
  apply sliceL 14 25 40 <;> decide +kernel

private theorem l12_14_26 : rowL 14 26 = true := by
  apply sliceL 14 26 41 <;> decide +kernel

private theorem l12_14_27 : rowL 14 27 = true := by
  apply sliceL 14 27 41 <;> decide +kernel

private theorem l12_14_28 : rowL 14 28 = true := by decide +kernel

private theorem l12_14_29 : rowL 14 29 = true := by decide +kernel

private theorem l12_14_30 : rowL 14 30 = true := by decide +kernel

theorem l12_14 : Sparse.segment (offsetCuts 34) 47 47 48 67 14 14 := by
  refine splitL 14
    l12_14_24 l12_14_25 l12_14_26 l12_14_27 l12_14_28 l12_14_29 l12_14_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
