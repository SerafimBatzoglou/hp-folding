module

public import SquareFold.SparseScan

@[expose] public section
namespace SquareFold.Middle.Sparse

set_option Elab.async false
set_option maxHeartbeats 15000000

theorem case18 : test 18 = true := by
  unfold test Scan.both
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply bands <;> decide +kernel

end SquareFold.Middle.Sparse
