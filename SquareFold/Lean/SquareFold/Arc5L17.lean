module

public import SquareFold.Arc5L16

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L17_19 : rowL 17 19 = true := by
  apply sliceL 17 19 33 <;> decide +kernel

private theorem L17_20 : rowL 17 20 = true := by
  apply sliceL 17 20 32 <;> decide +kernel

private theorem L17_21 : rowL 17 21 = true := by
  apply sliceL 17 21 32 <;> decide +kernel

private theorem L17_22 : rowL 17 22 = true := by decide +kernel

private theorem L17_23 : rowL 17 23 = true := by decide +kernel

private theorem L17_24 : rowL 17 24 = true := by decide +kernel

private theorem L17_25 : rowL 17 25 = true := by decide +kernel

private theorem L17_26 : rowL 17 26 = true := by decide +kernel

theorem L17 : Sparse.segment (arcCut 27) 37 37 38 53 17 17 := by
  exact splitL 17 L17_19 L17_20 L17_21 L17_22 L17_23 L17_24 L17_25 L17_26

end SquareFold.Middle.ArcScan
