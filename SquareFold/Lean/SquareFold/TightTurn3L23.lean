module

public import SquareFold.TightTurn3L19

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L20 : Sparse.segment (tightTurnCut 25) 34 34 35 49 20 20 := by
  apply cellsL 20
  all_goals apply Sparse.part_cover
  all_goals as_aux_lemma => decide +kernel

theorem L21 : Sparse.segment (tightTurnCut 25) 34 34 35 49 21 21 := by
  apply cellsL 21
  all_goals as_aux_lemma => decide +kernel

theorem L22 : Sparse.segment (tightTurnCut 25) 34 34 35 49 22 22 := by
  apply cellsL 22
  all_goals as_aux_lemma => decide +kernel

theorem L23 : Sparse.segment (tightTurnCut 25) 34 34 35 49 23 23 := by
  apply cellsL 23
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TightTurnScan
