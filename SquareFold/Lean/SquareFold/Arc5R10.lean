module

public import SquareFold.Arc5R9

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R10_19 : rowR 10 19 = true := by
  apply sliceR 10 19 34 <;> decide +kernel

private theorem R10_20 : rowR 10 20 = true := by
  apply sliceR 10 20 33 <;> decide +kernel

private theorem R10_21 : rowR 10 21 = true := by
  apply sliceR 10 21 33 <;> decide +kernel

private theorem R10_22 : rowR 10 22 = true := by decide +kernel

private theorem R10_23 : rowR 10 23 = true := by decide +kernel

private theorem R10_24 : rowR 10 24 = true := by decide +kernel

private theorem R10_25 : rowR 10 25 = true := by decide +kernel

private theorem R10_26 : rowR 10 26 = true := by decide +kernel

theorem R10 : Sparse.segment (arcCut 27) 37 38 37 53 10 10 := by
  exact splitR 10 R10_19 R10_20 R10_21 R10_22 R10_23 R10_24 R10_25 R10_26

end SquareFold.Middle.ArcScan
