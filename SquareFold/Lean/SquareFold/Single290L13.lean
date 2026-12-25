module

public import SquareFold.Single290L12

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L13_16 : rowL 13 16 = true := by
  apply sliceL 13 16 28 <;> decide +kernel

private theorem L13_17 : rowL 13 17 = true := by
  apply sliceL 13 17 27 <;> decide +kernel

private theorem L13_18 : rowL 13 18 = true := by decide +kernel

private theorem L13_19 : rowL 13 19 = true := by decide +kernel

private theorem L13_20 : rowL 13 20 = true := by decide +kernel

private theorem L13_21 : rowL 13 21 = true := by decide +kernel

theorem L13 : Sparse.segment (singleCut 22) 30 30 31 43 13 13 := by
  exact splitL 13 L13_16 L13_17 L13_18 L13_19 L13_20 L13_21

end SquareFold.Middle.SingleScan
