module

public import SquareFold.CountScan

@[expose] public section
namespace SquareFold.Middle.Count

set_option Elab.async false
set_option maxHeartbeats 24000000

theorem case16 : test 16 = true := by
  unfold test Scan.both
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply Sparse.bands <;> decide +kernel

end SquareFold.Middle.Count
