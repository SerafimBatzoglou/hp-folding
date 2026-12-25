module

public import SquareFold.Arc5L8

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L9_19 : rowL 9 19 = true := by
  apply sliceL 9 19 33 <;> decide +kernel

private theorem L9_20 : rowL 9 20 = true := by
  apply sliceL 9 20 32 <;> decide +kernel

private theorem L9_21 : rowL 9 21 = true := by
  apply sliceL 9 21 32 <;> decide +kernel

private theorem L9_22 : rowL 9 22 = true := by decide +kernel

private theorem L9_23 : rowL 9 23 = true := by decide +kernel

private theorem L9_24 : rowL 9 24 = true := by decide +kernel

private theorem L9_25 : rowL 9 25 = true := by decide +kernel

private theorem L9_26 : rowL 9 26 = true := by decide +kernel

theorem L9 : Sparse.segment (arcCut 27) 37 37 38 53 9 9 := by
  exact splitL 9 L9_19 L9_20 L9_21 L9_22 L9_23 L9_24 L9_25 L9_26

end SquareFold.Middle.ArcScan
