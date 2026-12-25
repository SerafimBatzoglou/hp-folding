module

public import SquareFold.TightTurn3L

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R5 : Sparse.segment (tightTurnCut 25) 34 35 34 49 0 5 := by
  apply Sparse.one
  decide +kernel

theorem R6 : Sparse.segment (tightTurnCut 25) 34 35 34 49 6 6 := by
  apply Sparse.one
  decide +kernel

theorem R7 : Sparse.segment (tightTurnCut 25) 34 35 34 49 7 7 := by
  apply cellsR 7
  all_goals as_aux_lemma => decide +kernel

theorem R8 : Sparse.segment (tightTurnCut 25) 34 35 34 49 8 8 := by
  apply cellsR 8
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TightTurnScan
