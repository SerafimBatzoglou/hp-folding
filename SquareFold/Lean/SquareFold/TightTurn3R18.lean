module

public import SquareFold.TightTurn3R17

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R18 : Sparse.segment (tightTurnCut 25) 34 35 34 49 18 18 := by
  apply cellsR 18
  all_goals apply Sparse.part_cover
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TightTurnScan
