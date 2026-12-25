module

public import SquareFold.TightTurn3L16

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L17 : Sparse.segment (tightTurnCut 25) 34 34 35 49 17 17 := by
  apply cellsL 17
  all_goals apply Sparse.part_cover
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TightTurnScan
