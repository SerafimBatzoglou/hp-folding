module

public import SquareFold.Arc5L12

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L13_19 : rowL 13 19 = true := by
  apply sliceL 13 19 33 <;> decide +kernel

private theorem L13_20 : rowL 13 20 = true := by
  apply sliceL 13 20 32 <;> decide +kernel

private theorem L13_21 : rowL 13 21 = true := by
  apply sliceL 13 21 32 <;> decide +kernel

private theorem L13_22 : rowL 13 22 = true := by decide +kernel

private theorem L13_23 : rowL 13 23 = true := by decide +kernel

private theorem L13_24 : rowL 13 24 = true := by decide +kernel

private theorem L13_25 : rowL 13 25 = true := by decide +kernel

private theorem L13_26 : rowL 13 26 = true := by decide +kernel

theorem L13 : Sparse.segment (arcCut 27) 37 37 38 53 13 13 := by
  exact splitL 13 L13_19 L13_20 L13_21 L13_22 L13_23 L13_24 L13_25 L13_26

end SquareFold.Middle.ArcScan
