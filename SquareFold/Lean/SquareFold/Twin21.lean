module

public import SquareFold.TwinScan

@[expose] public section
namespace SquareFold.Middle.TwinScan

set_option Elab.async false
set_option maxHeartbeats 24000000

theorem case21 : test 21 = true := by
  unfold test Scan.both
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply Sparse.bands <;> decide +kernel

end SquareFold.Middle.TwinScan
