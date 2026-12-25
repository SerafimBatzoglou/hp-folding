module

public import SquareFold.TightTurn3L9

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L10 : Sparse.segment (tightTurnCut 25) 34 34 35 49 10 10 := by
  apply cellsL 10
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TightTurnScan
