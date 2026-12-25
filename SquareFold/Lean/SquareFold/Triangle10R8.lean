module

public import SquareFold.Triangle10L

@[expose] public section
namespace SquareFold.Middle.TriangleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R5 : Sparse.segment (triangleCut 32) 44 45 44 63 0 5 := by
  apply Sparse.one
  decide +kernel

theorem R6 : Sparse.segment (triangleCut 32) 44 45 44 63 6 6 := by
  apply Sparse.one
  decide +kernel

theorem R7 : Sparse.segment (triangleCut 32) 44 45 44 63 7 7 := by
  apply cellsR 7
  all_goals as_aux_lemma => decide +kernel

theorem R8 : Sparse.segment (triangleCut 32) 44 45 44 63 8 8 := by
  apply cellsR 8
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TriangleScan
