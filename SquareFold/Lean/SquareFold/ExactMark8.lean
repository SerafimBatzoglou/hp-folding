module

public import SquareFold.ExactMarkScan

@[expose] public section
namespace SquareFold.Middle.ExactMarkScan

set_option Elab.async false
set_option maxHeartbeats 24000000

theorem case8 : test 8 = true := by
  have h : Scan.checked (Sparse.band (exactMarks 30) 0 64) 42 42 42 59 = true := by
    apply Sparse.bands <;> decide +kernel
  exact Bool.and_eq_true_iff.mpr ⟨h,h⟩

end SquareFold.Middle.ExactMarkScan
