module

public import SquareFold.CornerScan

@[expose] public section
namespace SquareFold.Middle.CornerScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem case291 : test 291 = true := by
  unfold test Scan.both
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply Sparse.bands <;> decide +kernel

end SquareFold.Middle.CornerScan
