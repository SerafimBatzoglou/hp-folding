module

public import SquareFold.Triangle10L16

@[expose] public section
namespace SquareFold.Middle.TriangleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L17 : Sparse.segment (triangleCut 32) 44 44 45 63 17 17 := by
  apply cellsL 17
  all_goals apply Sparse.part_cover
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TriangleScan
