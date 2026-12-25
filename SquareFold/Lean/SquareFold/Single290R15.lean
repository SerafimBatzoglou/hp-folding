module

public import SquareFold.Single290R14

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R15_15 : rowR 15 15 = true := by
  apply sliceR 15 15 28 <;> decide +kernel

private theorem R15_16 : rowR 15 16 = true := by
  apply sliceR 15 16 28 <;> decide +kernel

private theorem R15_17 : rowR 15 17 = true := by
  apply sliceR 15 17 27 <;> decide +kernel

private theorem R15_18 : rowR 15 18 = true := by decide +kernel

private theorem R15_19 : rowR 15 19 = true := by decide +kernel

private theorem R15_20 : rowR 15 20 = true := by decide +kernel

private theorem R15_21 : rowR 15 21 = true := by decide +kernel

theorem R15 : Sparse.segment (singleCut 22) 30 31 30 43 15 15 := by
  exact splitR 15 R15_15 R15_16 R15_17 R15_18 R15_19 R15_20 R15_21

end SquareFold.Middle.SingleScan
