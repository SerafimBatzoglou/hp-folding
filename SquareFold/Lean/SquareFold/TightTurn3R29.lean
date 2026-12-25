module

public import SquareFold.TightTurn3R23

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R24 : Sparse.segment (tightTurnCut 25) 34 35 34 49 24 24 := by
  apply cellsR 24
  all_goals as_aux_lemma => decide +kernel

theorem R25 : Sparse.segment (tightTurnCut 25) 34 35 34 49 25 25 := by
  apply Sparse.one
  decide +kernel

theorem R26 : Sparse.segment (tightTurnCut 25) 34 35 34 49 26 26 := by
  apply Sparse.one
  decide +kernel

theorem R27 : Sparse.segment (tightTurnCut 25) 34 35 34 49 27 27 := by
  apply Sparse.one
  decide +kernel

theorem R28 : Sparse.segment (tightTurnCut 25) 34 35 34 49 28 28 := by
  apply Sparse.one
  decide +kernel

theorem R29 : Sparse.segment (tightTurnCut 25) 34 35 34 49 29 29 := by
  apply Sparse.one
  decide +kernel

end SquareFold.Middle.TightTurnScan
