module

public import SquareFold.Single290L13

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L14_16 : rowL 14 16 = true := by
  apply sliceL 14 16 28 <;> decide +kernel

private theorem L14_17 : rowL 14 17 = true := by
  apply sliceL 14 17 27 <;> decide +kernel

private theorem L14_18 : rowL 14 18 = true := by decide +kernel

private theorem L14_19 : rowL 14 19 = true := by decide +kernel

private theorem L14_20 : rowL 14 20 = true := by decide +kernel

private theorem L14_21 : rowL 14 21 = true := by decide +kernel

theorem L14 : Sparse.segment (singleCut 22) 30 30 31 43 14 14 := by
  exact splitL 14 L14_16 L14_17 L14_18 L14_19 L14_20 L14_21

end SquareFold.Middle.SingleScan
