module

public import SquareFold.ReturnScan

@[expose] public section
namespace SquareFold.Middle.ReturnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem r11_7 : Sparse.segment (returns 33) 46 46 46 65 0 7 := by
  apply Sparse.one
  decide +kernel

theorem r11_8 : Sparse.segment (returns 33) 46 46 46 65 8 8 := by
  apply Sparse.one
  decide +kernel

end SquareFold.Middle.ReturnScan
