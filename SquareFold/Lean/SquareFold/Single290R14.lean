module

public import SquareFold.Single290R13

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R14_15 : rowR 14 15 = true := by
  apply sliceR 14 15 28 <;> decide +kernel

private theorem R14_16 : rowR 14 16 = true := by
  apply sliceR 14 16 28 <;> decide +kernel

private theorem R14_17 : rowR 14 17 = true := by
  apply sliceR 14 17 27 <;> decide +kernel

private theorem R14_18 : rowR 14 18 = true := by decide +kernel

private theorem R14_19 : rowR 14 19 = true := by decide +kernel

private theorem R14_20 : rowR 14 20 = true := by decide +kernel

private theorem R14_21 : rowR 14 21 = true := by decide +kernel

theorem R14 : Sparse.segment (singleCut 22) 30 31 30 43 14 14 := by
  exact splitR 14 R14_15 R14_16 R14_17 R14_18 R14_19 R14_20 R14_21

end SquareFold.Middle.SingleScan
