module

public import SquareFold.Triangle10L10

@[expose] public section
namespace SquareFold.Middle.TriangleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L11 : Sparse.segment (triangleCut 32) 44 44 45 63 11 11 := by
  apply cellsL 11
  all_goals apply Sparse.part_cover
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TriangleScan
