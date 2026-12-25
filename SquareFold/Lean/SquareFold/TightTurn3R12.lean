module

public import SquareFold.TightTurn3R11

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R12 : Sparse.segment (tightTurnCut 25) 34 35 34 49 12 12 := by
  apply cellsR 12
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TightTurnScan
