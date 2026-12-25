module

public import SquareFold.Triangle10R28

@[expose] public section
namespace SquareFold.Middle.TriangleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R29 : Sparse.segment (triangleCut 32) 44 45 44 63 29 29 := by
  apply cellsR 29
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TriangleScan
