module

public import SquareFold.TightTurn3L23

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L24 : Sparse.segment (tightTurnCut 25) 34 34 35 49 24 24 := by
  apply cellsL 24
  all_goals as_aux_lemma => decide +kernel

theorem L25 : Sparse.segment (tightTurnCut 25) 34 34 35 49 25 25 := by
  apply Sparse.one
  decide +kernel

theorem L26 : Sparse.segment (tightTurnCut 25) 34 34 35 49 26 26 := by
  apply Sparse.one
  decide +kernel

theorem L27 : Sparse.segment (tightTurnCut 25) 34 34 35 49 27 27 := by
  apply Sparse.one
  decide +kernel

theorem L28 : Sparse.segment (tightTurnCut 25) 34 34 35 49 28 28 := by
  apply Sparse.one
  decide +kernel

theorem L29 : Sparse.segment (tightTurnCut 25) 34 34 35 49 29 29 := by
  apply Sparse.one
  decide +kernel

end SquareFold.Middle.TightTurnScan
