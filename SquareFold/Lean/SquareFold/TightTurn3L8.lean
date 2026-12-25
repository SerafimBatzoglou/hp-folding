module

public import SquareFold.TightTurn3Cells

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L5 : Sparse.segment (tightTurnCut 25) 34 34 35 49 0 5 := by
  apply Sparse.one
  decide +kernel

theorem L6 : Sparse.segment (tightTurnCut 25) 34 34 35 49 6 6 := by
  apply Sparse.one
  decide +kernel

theorem L7 : Sparse.segment (tightTurnCut 25) 34 34 35 49 7 7 := by
  apply cellsL 7
  all_goals as_aux_lemma => decide +kernel

theorem L8 : Sparse.segment (tightTurnCut 25) 34 34 35 49 8 8 := by
  apply cellsL 8
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TightTurnScan
