module

public import SquareFold.Arc5L17

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L18_19 : rowL 18 19 = true := by
  apply sliceL 18 19 33 <;> decide +kernel

private theorem L18_20 : rowL 18 20 = true := by
  apply sliceL 18 20 32 <;> decide +kernel

private theorem L18_21 : rowL 18 21 = true := by
  apply sliceL 18 21 32 <;> decide +kernel

private theorem L18_22 : rowL 18 22 = true := by decide +kernel

private theorem L18_23 : rowL 18 23 = true := by decide +kernel

private theorem L18_24 : rowL 18 24 = true := by decide +kernel

private theorem L18_25 : rowL 18 25 = true := by decide +kernel

private theorem L18_26 : rowL 18 26 = true := by decide +kernel

theorem L18 : Sparse.segment (arcCut 27) 37 37 38 53 18 18 := by
  exact splitL 18 L18_19 L18_20 L18_21 L18_22 L18_23 L18_24 L18_25 L18_26

end SquareFold.Middle.ArcScan
