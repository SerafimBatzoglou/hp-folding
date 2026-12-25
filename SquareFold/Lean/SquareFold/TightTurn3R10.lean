module

public import SquareFold.TightTurn3R9

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R10 : Sparse.segment (tightTurnCut 25) 34 35 34 49 10 10 := by
  apply cellsR 10
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TightTurnScan
