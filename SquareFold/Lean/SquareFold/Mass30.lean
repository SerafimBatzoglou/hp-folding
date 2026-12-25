module

public import SquareFold.MassScan

@[expose] public section
namespace SquareFold.Middle.Mass

set_option Elab.async false
set_option maxHeartbeats 15000000

theorem case30 : test 30 = true := by
  unfold test Scan.both
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply bands <;> decide +kernel

end SquareFold.Middle.Mass
