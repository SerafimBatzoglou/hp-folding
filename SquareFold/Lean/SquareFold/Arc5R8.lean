module

public import SquareFold.Arc5RLow

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R8_19 : rowR 8 19 = true := by
  apply sliceR 8 19 34 <;> decide +kernel

private theorem R8_20 : rowR 8 20 = true := by
  apply sliceR 8 20 33 <;> decide +kernel

private theorem R8_21 : rowR 8 21 = true := by
  apply sliceR 8 21 33 <;> decide +kernel

private theorem R8_22 : rowR 8 22 = true := by decide +kernel

private theorem R8_23 : rowR 8 23 = true := by decide +kernel

private theorem R8_24 : rowR 8 24 = true := by decide +kernel

private theorem R8_25 : rowR 8 25 = true := by decide +kernel

private theorem R8_26 : rowR 8 26 = true := by decide +kernel

theorem R8 : Sparse.segment (arcCut 27) 37 38 37 53 8 8 := by
  exact splitR 8 R8_19 R8_20 R8_21 R8_22 R8_23 R8_24 R8_25 R8_26

end SquareFold.Middle.ArcScan
