module

public import SquareFold.Arc5R14

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R15_19 : rowR 15 19 = true := by
  apply sliceR 15 19 34 <;> decide +kernel

private theorem R15_20 : rowR 15 20 = true := by
  apply sliceR 15 20 33 <;> decide +kernel

private theorem R15_21 : rowR 15 21 = true := by
  apply sliceR 15 21 33 <;> decide +kernel

private theorem R15_22 : rowR 15 22 = true := by decide +kernel

private theorem R15_23 : rowR 15 23 = true := by decide +kernel

private theorem R15_24 : rowR 15 24 = true := by decide +kernel

private theorem R15_25 : rowR 15 25 = true := by decide +kernel

private theorem R15_26 : rowR 15 26 = true := by decide +kernel

theorem R15 : Sparse.segment (arcCut 27) 37 38 37 53 15 15 := by
  exact splitR 15 R15_19 R15_20 R15_21 R15_22 R15_23 R15_24 R15_25 R15_26

end SquareFold.Middle.ArcScan
