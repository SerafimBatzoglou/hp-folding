module

public import SquareFold.Arc5R13

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R14_19 : rowR 14 19 = true := by
  apply sliceR 14 19 34 <;> decide +kernel

private theorem R14_20 : rowR 14 20 = true := by
  apply sliceR 14 20 33 <;> decide +kernel

private theorem R14_21 : rowR 14 21 = true := by
  apply sliceR 14 21 33 <;> decide +kernel

private theorem R14_22 : rowR 14 22 = true := by decide +kernel

private theorem R14_23 : rowR 14 23 = true := by decide +kernel

private theorem R14_24 : rowR 14 24 = true := by decide +kernel

private theorem R14_25 : rowR 14 25 = true := by decide +kernel

private theorem R14_26 : rowR 14 26 = true := by decide +kernel

theorem R14 : Sparse.segment (arcCut 27) 37 38 37 53 14 14 := by
  exact splitR 14 R14_19 R14_20 R14_21 R14_22 R14_23 R14_24 R14_25 R14_26

end SquareFold.Middle.ArcScan
