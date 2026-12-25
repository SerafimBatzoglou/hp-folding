module

public import SquareFold.Arc5R8

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R9_19 : rowR 9 19 = true := by
  apply sliceR 9 19 34 <;> decide +kernel

private theorem R9_20 : rowR 9 20 = true := by
  apply sliceR 9 20 33 <;> decide +kernel

private theorem R9_21 : rowR 9 21 = true := by
  apply sliceR 9 21 33 <;> decide +kernel

private theorem R9_22 : rowR 9 22 = true := by decide +kernel

private theorem R9_23 : rowR 9 23 = true := by decide +kernel

private theorem R9_24 : rowR 9 24 = true := by decide +kernel

private theorem R9_25 : rowR 9 25 = true := by decide +kernel

private theorem R9_26 : rowR 9 26 = true := by decide +kernel

theorem R9 : Sparse.segment (arcCut 27) 37 38 37 53 9 9 := by
  exact splitR 9 R9_19 R9_20 R9_21 R9_22 R9_23 R9_24 R9_25 R9_26

end SquareFold.Middle.ArcScan
