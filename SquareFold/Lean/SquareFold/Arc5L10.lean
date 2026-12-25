module

public import SquareFold.Arc5L9

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L10_19 : rowL 10 19 = true := by
  apply sliceL 10 19 33 <;> decide +kernel

private theorem L10_20 : rowL 10 20 = true := by
  apply sliceL 10 20 32 <;> decide +kernel

private theorem L10_21 : rowL 10 21 = true := by
  apply sliceL 10 21 32 <;> decide +kernel

private theorem L10_22 : rowL 10 22 = true := by decide +kernel

private theorem L10_23 : rowL 10 23 = true := by decide +kernel

private theorem L10_24 : rowL 10 24 = true := by decide +kernel

private theorem L10_25 : rowL 10 25 = true := by decide +kernel

private theorem L10_26 : rowL 10 26 = true := by decide +kernel

theorem L10 : Sparse.segment (arcCut 27) 37 37 38 53 10 10 := by
  exact splitL 10 L10_19 L10_20 L10_21 L10_22 L10_23 L10_24 L10_25 L10_26

end SquareFold.Middle.ArcScan
