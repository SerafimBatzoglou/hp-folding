module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12L16

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem l12_17_24 : rowL 17 24 = true := by
  apply sliceL 17 24 40 <;> decide +kernel

private theorem l12_17_25 : rowL 17 25 = true := by
  apply sliceL 17 25 40 <;> decide +kernel

private theorem l12_17_26 : rowL 17 26 = true := by
  apply sliceL 17 26 41 <;> decide +kernel

private theorem l12_17_27 : rowL 17 27 = true := by
  apply sliceL 17 27 41 <;> decide +kernel

private theorem l12_17_28 : rowL 17 28 = true := by decide +kernel

private theorem l12_17_29 : rowL 17 29 = true := by decide +kernel

private theorem l12_17_30 : rowL 17 30 = true := by decide +kernel

theorem l12_17 : Sparse.segment (offsetCuts 34) 47 47 48 67 17 17 := by
  refine splitL 17
    l12_17_24 l12_17_25 l12_17_26 l12_17_27 l12_17_28 l12_17_29 l12_17_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
