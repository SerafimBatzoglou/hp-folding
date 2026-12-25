module

public import SquareFold.Arc5LLow

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L8_19 : rowL 8 19 = true := by
  apply sliceL 8 19 33 <;> decide +kernel

private theorem L8_20 : rowL 8 20 = true := by
  apply sliceL 8 20 32 <;> decide +kernel

private theorem L8_21 : rowL 8 21 = true := by
  apply sliceL 8 21 32 <;> decide +kernel

private theorem L8_22 : rowL 8 22 = true := by decide +kernel

private theorem L8_23 : rowL 8 23 = true := by decide +kernel

private theorem L8_24 : rowL 8 24 = true := by decide +kernel

private theorem L8_25 : rowL 8 25 = true := by decide +kernel

private theorem L8_26 : rowL 8 26 = true := by decide +kernel

theorem L8 : Sparse.segment (arcCut 27) 37 37 38 53 8 8 := by
  exact splitL 8 L8_19 L8_20 L8_21 L8_22 L8_23 L8_24 L8_25 L8_26

end SquareFold.Middle.ArcScan
