module

public import SquareFold.Arc5R11

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R12_19 : rowR 12 19 = true := by
  apply sliceR 12 19 34 <;> decide +kernel

private theorem R12_20 : rowR 12 20 = true := by
  apply sliceR 12 20 33 <;> decide +kernel

private theorem R12_21 : rowR 12 21 = true := by
  apply sliceR 12 21 33 <;> decide +kernel

private theorem R12_22 : rowR 12 22 = true := by decide +kernel

private theorem R12_23 : rowR 12 23 = true := by decide +kernel

private theorem R12_24 : rowR 12 24 = true := by decide +kernel

private theorem R12_25 : rowR 12 25 = true := by decide +kernel

private theorem R12_26 : rowR 12 26 = true := by decide +kernel

theorem R12 : Sparse.segment (arcCut 27) 37 38 37 53 12 12 := by
  exact splitR 12 R12_19 R12_20 R12_21 R12_22 R12_23 R12_24 R12_25 R12_26

end SquareFold.Middle.ArcScan
