module

public import SquareFold.SwingScan

@[expose] public section
namespace SquareFold.Middle.SwingScan

set_option Elab.async false
set_option maxHeartbeats 24000000

theorem case20 : test 20 = true := by
  unfold test Scan.both
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply Sparse.bands <;> decide +kernel

end SquareFold.Middle.SwingScan
