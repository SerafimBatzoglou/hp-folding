module

public import SquareFold.Arc5R10

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R11_19 : rowR 11 19 = true := by
  apply sliceR 11 19 34 <;> decide +kernel

private theorem R11_20 : rowR 11 20 = true := by
  apply sliceR 11 20 33 <;> decide +kernel

private theorem R11_21 : rowR 11 21 = true := by
  apply sliceR 11 21 33 <;> decide +kernel

private theorem R11_22 : rowR 11 22 = true := by decide +kernel

private theorem R11_23 : rowR 11 23 = true := by decide +kernel

private theorem R11_24 : rowR 11 24 = true := by decide +kernel

private theorem R11_25 : rowR 11 25 = true := by decide +kernel

private theorem R11_26 : rowR 11 26 = true := by decide +kernel

theorem R11 : Sparse.segment (arcCut 27) 37 38 37 53 11 11 := by
  exact splitR 11 R11_19 R11_20 R11_21 R11_22 R11_23 R11_24 R11_25 R11_26

end SquareFold.Middle.ArcScan
