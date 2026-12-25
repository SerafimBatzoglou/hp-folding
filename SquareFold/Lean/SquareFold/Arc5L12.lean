module

public import SquareFold.Arc5L11

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L12_19 : rowL 12 19 = true := by
  apply sliceL 12 19 33 <;> decide +kernel

private theorem L12_20 : rowL 12 20 = true := by
  apply sliceL 12 20 32 <;> decide +kernel

private theorem L12_21 : rowL 12 21 = true := by
  apply sliceL 12 21 32 <;> decide +kernel

private theorem L12_22 : rowL 12 22 = true := by decide +kernel

private theorem L12_23 : rowL 12 23 = true := by decide +kernel

private theorem L12_24 : rowL 12 24 = true := by decide +kernel

private theorem L12_25 : rowL 12 25 = true := by decide +kernel

private theorem L12_26 : rowL 12 26 = true := by decide +kernel

theorem L12 : Sparse.segment (arcCut 27) 37 37 38 53 12 12 := by
  exact splitL 12 L12_19 L12_20 L12_21 L12_22 L12_23 L12_24 L12_25 L12_26

end SquareFold.Middle.ArcScan
