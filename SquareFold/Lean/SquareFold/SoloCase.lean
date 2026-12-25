module

public import SquareFold.SoloTest

@[expose] public section
namespace SquareFold.Middle

set_option Elab.async false
set_option maxHeartbeats 15000000

theorem solo25 : soloTest 25 = true := by
  unfold soloTest Scan.both
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply Scan.bands <;> decide +kernel

end SquareFold.Middle
