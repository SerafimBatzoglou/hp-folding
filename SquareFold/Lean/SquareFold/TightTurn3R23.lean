module

public import SquareFold.TightTurn3R19

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R20 : Sparse.segment (tightTurnCut 25) 34 35 34 49 20 20 := by
  apply cellsR 20
  all_goals apply Sparse.part_cover
  all_goals as_aux_lemma => decide +kernel

theorem R21 : Sparse.segment (tightTurnCut 25) 34 35 34 49 21 21 := by
  apply cellsR 21
  all_goals as_aux_lemma => decide +kernel

theorem R22 : Sparse.segment (tightTurnCut 25) 34 35 34 49 22 22 := by
  apply cellsR 22
  all_goals as_aux_lemma => decide +kernel

theorem R23 : Sparse.segment (tightTurnCut 25) 34 35 34 49 23 23 := by
  apply cellsR 23
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.TightTurnScan
