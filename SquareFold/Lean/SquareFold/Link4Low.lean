module

public import SquareFold.LinkScan

@[expose] public section
namespace SquareFold.Middle.LinkScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem r4_7 : Sparse.segment (linked 26) 36 36 36 51 0 7 := by
  apply Sparse.one
  decide +kernel

theorem r4_8 : Sparse.segment (linked 26) 36 36 36 51 8 8 := by
  apply Sparse.one
  decide +kernel

end SquareFold.Middle.LinkScan
