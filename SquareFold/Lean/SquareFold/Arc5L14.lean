module

public import SquareFold.Arc5L13

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L14_19 : rowL 14 19 = true := by
  apply sliceL 14 19 33 <;> decide +kernel

private theorem L14_20 : rowL 14 20 = true := by
  apply sliceL 14 20 32 <;> decide +kernel

private theorem L14_21 : rowL 14 21 = true := by
  apply sliceL 14 21 32 <;> decide +kernel

private theorem L14_22 : rowL 14 22 = true := by decide +kernel

private theorem L14_23 : rowL 14 23 = true := by decide +kernel

private theorem L14_24 : rowL 14 24 = true := by decide +kernel

private theorem L14_25 : rowL 14 25 = true := by decide +kernel

private theorem L14_26 : rowL 14 26 = true := by decide +kernel

theorem L14 : Sparse.segment (arcCut 27) 37 37 38 53 14 14 := by
  exact splitL 14 L14_19 L14_20 L14_21 L14_22 L14_23 L14_24 L14_25 L14_26

end SquareFold.Middle.ArcScan
