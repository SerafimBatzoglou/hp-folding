module

public import SquareFold.Single290L10

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L11_16 : rowL 11 16 = true := by
  apply sliceL 11 16 28 <;> decide +kernel

private theorem L11_17 : rowL 11 17 = true := by
  apply sliceL 11 17 27 <;> decide +kernel

private theorem L11_18 : rowL 11 18 = true := by decide +kernel

private theorem L11_19 : rowL 11 19 = true := by decide +kernel

private theorem L11_20 : rowL 11 20 = true := by decide +kernel

private theorem L11_21 : rowL 11 21 = true := by decide +kernel

theorem L11 : Sparse.segment (singleCut 22) 30 30 31 43 11 11 := by
  exact splitL 11 L11_16 L11_17 L11_18 L11_19 L11_20 L11_21

end SquareFold.Middle.SingleScan
