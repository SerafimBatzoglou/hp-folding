module

public import SquareFold.Triangle10R24

@[expose] public section
namespace SquareFold.Middle.TriangleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R25 : Sparse.segment (triangleCut 32) 44 45 44 63 25 25 := by
  apply cellsR 25
  all_goals apply Sparse.part_cover
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TriangleScan
