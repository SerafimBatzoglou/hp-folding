module

public import SquareFold.Single290L9

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L10_16 : rowL 10 16 = true := by
  apply sliceL 10 16 28 <;> decide +kernel

private theorem L10_17 : rowL 10 17 = true := by
  apply sliceL 10 17 27 <;> decide +kernel

private theorem L10_18 : rowL 10 18 = true := by decide +kernel

private theorem L10_19 : rowL 10 19 = true := by decide +kernel

private theorem L10_20 : rowL 10 20 = true := by decide +kernel

private theorem L10_21 : rowL 10 21 = true := by decide +kernel

theorem L10 : Sparse.segment (singleCut 22) 30 30 31 43 10 10 := by
  exact splitL 10 L10_16 L10_17 L10_18 L10_19 L10_20 L10_21

end SquareFold.Middle.SingleScan
