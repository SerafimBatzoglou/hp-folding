module

public import SquareFold.Arc5R15

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R16_19 : rowR 16 19 = true := by
  apply sliceR 16 19 34 <;> decide +kernel

private theorem R16_20 : rowR 16 20 = true := by
  apply sliceR 16 20 33 <;> decide +kernel

private theorem R16_21 : rowR 16 21 = true := by
  apply sliceR 16 21 33 <;> decide +kernel

private theorem R16_22 : rowR 16 22 = true := by decide +kernel

private theorem R16_23 : rowR 16 23 = true := by decide +kernel

private theorem R16_24 : rowR 16 24 = true := by decide +kernel

private theorem R16_25 : rowR 16 25 = true := by decide +kernel

private theorem R16_26 : rowR 16 26 = true := by decide +kernel

theorem R16 : Sparse.segment (arcCut 27) 37 38 37 53 16 16 := by
  exact splitR 16 R16_19 R16_20 R16_21 R16_22 R16_23 R16_24 R16_25 R16_26

end SquareFold.Middle.ArcScan
