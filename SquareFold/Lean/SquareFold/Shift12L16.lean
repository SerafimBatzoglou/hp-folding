module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12L15

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem l12_16_24 : rowL 16 24 = true := by
  apply sliceL 16 24 40 <;> decide +kernel

private theorem l12_16_25 : rowL 16 25 = true := by
  apply sliceL 16 25 40 <;> decide +kernel

private theorem l12_16_26 : rowL 16 26 = true := by
  apply sliceL 16 26 41 <;> decide +kernel

private theorem l12_16_27 : rowL 16 27 = true := by
  apply sliceL 16 27 41 <;> decide +kernel

private theorem l12_16_28 : rowL 16 28 = true := by decide +kernel

private theorem l12_16_29 : rowL 16 29 = true := by decide +kernel

private theorem l12_16_30 : rowL 16 30 = true := by decide +kernel

theorem l12_16 : Sparse.segment (offsetCuts 34) 47 47 48 67 16 16 := by
  refine splitL 16
    l12_16_24 l12_16_25 l12_16_26 l12_16_27 l12_16_28 l12_16_29 l12_16_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
