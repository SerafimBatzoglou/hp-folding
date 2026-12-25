module

public import SquareFold.Arc5R17

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R18_19 : rowR 18 19 = true := by
  apply sliceR 18 19 34 <;> decide +kernel

private theorem R18_20 : rowR 18 20 = true := by
  apply sliceR 18 20 33 <;> decide +kernel

private theorem R18_21 : rowR 18 21 = true := by
  apply sliceR 18 21 33 <;> decide +kernel

private theorem R18_22 : rowR 18 22 = true := by decide +kernel

private theorem R18_23 : rowR 18 23 = true := by decide +kernel

private theorem R18_24 : rowR 18 24 = true := by decide +kernel

private theorem R18_25 : rowR 18 25 = true := by decide +kernel

private theorem R18_26 : rowR 18 26 = true := by decide +kernel

theorem R18 : Sparse.segment (arcCut 27) 37 38 37 53 18 18 := by
  exact splitR 18 R18_19 R18_20 R18_21 R18_22 R18_23 R18_24 R18_25 R18_26

end SquareFold.Middle.ArcScan
