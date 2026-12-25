module

public import SquareFold.Single290L11

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L12_16 : rowL 12 16 = true := by
  apply sliceL 12 16 28 <;> decide +kernel

private theorem L12_17 : rowL 12 17 = true := by
  apply sliceL 12 17 27 <;> decide +kernel

private theorem L12_18 : rowL 12 18 = true := by decide +kernel

private theorem L12_19 : rowL 12 19 = true := by decide +kernel

private theorem L12_20 : rowL 12 20 = true := by decide +kernel

private theorem L12_21 : rowL 12 21 = true := by decide +kernel

theorem L12 : Sparse.segment (singleCut 22) 30 30 31 43 12 12 := by
  exact splitL 12 L12_16 L12_17 L12_18 L12_19 L12_20 L12_21

end SquareFold.Middle.SingleScan
