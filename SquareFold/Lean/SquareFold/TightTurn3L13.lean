module

public import SquareFold.TightTurn3L12

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L13 : Sparse.segment (tightTurnCut 25) 34 34 35 49 13 13 := by
  apply cellsL 13
  all_goals apply Sparse.part_cover
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TightTurnScan
