module

public import SquareFold.CornerScan

@[expose] public section
namespace SquareFold.Middle.CornerScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem case13 : test 13 = true := by
  have h : Scan.checked (Sparse.band (corners 35) 0 64) 49 49 49 69 = true := by
    apply Sparse.bands <;> decide +kernel
  exact Bool.and_eq_true_iff.mpr ⟨h,h⟩

end SquareFold.Middle.CornerScan
