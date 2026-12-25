module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12L14

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem l12_15_24 : rowL 15 24 = true := by
  apply sliceL 15 24 40 <;> decide +kernel

private theorem l12_15_25 : rowL 15 25 = true := by
  apply sliceL 15 25 40 <;> decide +kernel

private theorem l12_15_26 : rowL 15 26 = true := by
  apply sliceL 15 26 41 <;> decide +kernel

private theorem l12_15_27 : rowL 15 27 = true := by
  apply sliceL 15 27 41 <;> decide +kernel

private theorem l12_15_28 : rowL 15 28 = true := by decide +kernel

private theorem l12_15_29 : rowL 15 29 = true := by decide +kernel

private theorem l12_15_30 : rowL 15 30 = true := by decide +kernel

theorem l12_15 : Sparse.segment (offsetCuts 34) 47 47 48 67 15 15 := by
  refine splitL 15
    l12_15_24 l12_15_25 l12_15_26 l12_15_27 l12_15_28 l12_15_29 l12_15_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
