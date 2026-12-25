module

public import SquareFold.Arc5L14

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L15_19 : rowL 15 19 = true := by
  apply sliceL 15 19 33 <;> decide +kernel

private theorem L15_20 : rowL 15 20 = true := by
  apply sliceL 15 20 32 <;> decide +kernel

private theorem L15_21 : rowL 15 21 = true := by
  apply sliceL 15 21 32 <;> decide +kernel

private theorem L15_22 : rowL 15 22 = true := by decide +kernel

private theorem L15_23 : rowL 15 23 = true := by decide +kernel

private theorem L15_24 : rowL 15 24 = true := by decide +kernel

private theorem L15_25 : rowL 15 25 = true := by decide +kernel

private theorem L15_26 : rowL 15 26 = true := by decide +kernel

theorem L15 : Sparse.segment (arcCut 27) 37 37 38 53 15 15 := by
  exact splitL 15 L15_19 L15_20 L15_21 L15_22 L15_23 L15_24 L15_25 L15_26

end SquareFold.Middle.ArcScan
