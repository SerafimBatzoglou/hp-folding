module

public import SquareFold.Arc5R16

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R17_19 : rowR 17 19 = true := by
  apply sliceR 17 19 34 <;> decide +kernel

private theorem R17_20 : rowR 17 20 = true := by
  apply sliceR 17 20 33 <;> decide +kernel

private theorem R17_21 : rowR 17 21 = true := by
  apply sliceR 17 21 33 <;> decide +kernel

private theorem R17_22 : rowR 17 22 = true := by decide +kernel

private theorem R17_23 : rowR 17 23 = true := by decide +kernel

private theorem R17_24 : rowR 17 24 = true := by decide +kernel

private theorem R17_25 : rowR 17 25 = true := by decide +kernel

private theorem R17_26 : rowR 17 26 = true := by decide +kernel

theorem R17 : Sparse.segment (arcCut 27) 37 38 37 53 17 17 := by
  exact splitR 17 R17_19 R17_20 R17_21 R17_22 R17_23 R17_24 R17_25 R17_26

end SquareFold.Middle.ArcScan
