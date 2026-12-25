module

public import SquareFold.ShiftSplit
public import SquareFold.Shift12L10

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem l12_11_24 : rowL 11 24 = true := by
  apply sliceL 11 24 40 <;> decide +kernel

private theorem l12_11_25 : rowL 11 25 = true := by
  apply sliceL 11 25 40 <;> decide +kernel

private theorem l12_11_26 : rowL 11 26 = true := by
  apply sliceL 11 26 41 <;> decide +kernel

private theorem l12_11_27 : rowL 11 27 = true := by
  apply sliceL 11 27 41 <;> decide +kernel

private theorem l12_11_28 : rowL 11 28 = true := by decide +kernel

private theorem l12_11_29 : rowL 11 29 = true := by decide +kernel

private theorem l12_11_30 : rowL 11 30 = true := by decide +kernel

theorem l12_11 : Sparse.segment (offsetCuts 34) 47 47 48 67 11 11 := by
  refine splitL 11
    l12_11_24 l12_11_25 l12_11_26 l12_11_27 l12_11_28 l12_11_29 l12_11_30 ?_
  decide +kernel

end SquareFold.Middle.ShiftScan
