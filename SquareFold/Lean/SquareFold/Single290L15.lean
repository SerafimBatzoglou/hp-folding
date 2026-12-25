module

public import SquareFold.Single290L14

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L15_16 : rowL 15 16 = true := by
  apply sliceL 15 16 28 <;> decide +kernel

private theorem L15_17 : rowL 15 17 = true := by
  apply sliceL 15 17 27 <;> decide +kernel

private theorem L15_18 : rowL 15 18 = true := by decide +kernel

private theorem L15_19 : rowL 15 19 = true := by decide +kernel

private theorem L15_20 : rowL 15 20 = true := by decide +kernel

private theorem L15_21 : rowL 15 21 = true := by decide +kernel

theorem L15 : Sparse.segment (singleCut 22) 30 30 31 43 15 15 := by
  exact splitL 15 L15_16 L15_17 L15_18 L15_19 L15_20 L15_21

end SquareFold.Middle.SingleScan
