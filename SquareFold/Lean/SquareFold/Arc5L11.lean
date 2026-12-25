module

public import SquareFold.Arc5L10

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L11_19 : rowL 11 19 = true := by
  apply sliceL 11 19 33 <;> decide +kernel

private theorem L11_20 : rowL 11 20 = true := by
  apply sliceL 11 20 32 <;> decide +kernel

private theorem L11_21 : rowL 11 21 = true := by
  apply sliceL 11 21 32 <;> decide +kernel

private theorem L11_22 : rowL 11 22 = true := by decide +kernel

private theorem L11_23 : rowL 11 23 = true := by decide +kernel

private theorem L11_24 : rowL 11 24 = true := by decide +kernel

private theorem L11_25 : rowL 11 25 = true := by decide +kernel

private theorem L11_26 : rowL 11 26 = true := by decide +kernel

theorem L11 : Sparse.segment (arcCut 27) 37 37 38 53 11 11 := by
  exact splitL 11 L11_19 L11_20 L11_21 L11_22 L11_23 L11_24 L11_25 L11_26

end SquareFold.Middle.ArcScan
