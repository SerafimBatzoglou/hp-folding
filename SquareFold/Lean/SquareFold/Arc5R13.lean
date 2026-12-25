module

public import SquareFold.Arc5R12

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R13_19 : rowR 13 19 = true := by
  apply sliceR 13 19 34 <;> decide +kernel

private theorem R13_20 : rowR 13 20 = true := by
  apply sliceR 13 20 33 <;> decide +kernel

private theorem R13_21 : rowR 13 21 = true := by
  apply sliceR 13 21 33 <;> decide +kernel

private theorem R13_22 : rowR 13 22 = true := by decide +kernel

private theorem R13_23 : rowR 13 23 = true := by decide +kernel

private theorem R13_24 : rowR 13 24 = true := by decide +kernel

private theorem R13_25 : rowR 13 25 = true := by decide +kernel

private theorem R13_26 : rowR 13 26 = true := by decide +kernel

theorem R13 : Sparse.segment (arcCut 27) 37 38 37 53 13 13 := by
  exact splitR 13 R13_19 R13_20 R13_21 R13_22 R13_23 R13_24 R13_25 R13_26

end SquareFold.Middle.ArcScan
