module

public import SquareFold.Triangle10R29

@[expose] public section
namespace SquareFold.Middle.TriangleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R30 : Sparse.segment (triangleCut 32) 44 45 44 63 30 30 := by
  apply cellsR 30
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TriangleScan
