module

public import SquareFold.Arc5L15

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L16_19 : rowL 16 19 = true := by
  apply sliceL 16 19 33 <;> decide +kernel

private theorem L16_20 : rowL 16 20 = true := by
  apply sliceL 16 20 32 <;> decide +kernel

private theorem L16_21 : rowL 16 21 = true := by
  apply sliceL 16 21 32 <;> decide +kernel

private theorem L16_22 : rowL 16 22 = true := by decide +kernel

private theorem L16_23 : rowL 16 23 = true := by decide +kernel

private theorem L16_24 : rowL 16 24 = true := by decide +kernel

private theorem L16_25 : rowL 16 25 = true := by decide +kernel

private theorem L16_26 : rowL 16 26 = true := by decide +kernel

theorem L16 : Sparse.segment (arcCut 27) 37 37 38 53 16 16 := by
  exact splitL 16 L16_19 L16_20 L16_21 L16_22 L16_23 L16_24 L16_25 L16_26

end SquareFold.Middle.ArcScan
