module

public import SquareFold.Triangle10R8

@[expose] public section
namespace SquareFold.Middle.TriangleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R9 : Sparse.segment (triangleCut 32) 44 45 44 63 9 9 := by
  apply cellsR 9
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TriangleScan
