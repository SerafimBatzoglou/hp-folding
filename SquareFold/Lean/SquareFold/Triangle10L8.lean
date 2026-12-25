module

public import SquareFold.Triangle10Cells

@[expose] public section
namespace SquareFold.Middle.TriangleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L5 : Sparse.segment (triangleCut 32) 44 44 45 63 0 5 := by
  apply Sparse.one
  decide +kernel

theorem L6 : Sparse.segment (triangleCut 32) 44 44 45 63 6 6 := by
  apply Sparse.one
  decide +kernel

theorem L7 : Sparse.segment (triangleCut 32) 44 44 45 63 7 7 := by
  apply cellsL 7
  all_goals as_aux_lemma => decide +kernel

theorem L8 : Sparse.segment (triangleCut 32) 44 44 45 63 8 8 := by
  apply cellsL 8
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TriangleScan
