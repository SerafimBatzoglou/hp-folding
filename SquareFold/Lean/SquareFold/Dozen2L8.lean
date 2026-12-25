module

public import SquareFold.Dozen2Cells

@[expose] public section
namespace SquareFold.Middle.DozenScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L5 : Sparse.segment (dozenCut 24) 33 33 33 47 0 5 := by
  apply Sparse.one
  decide +kernel

theorem L6 : Sparse.segment (dozenCut 24) 33 33 33 47 6 6 := by
  apply Sparse.one
  decide +kernel

theorem L7 : Sparse.segment (dozenCut 24) 33 33 33 47 7 7 := by
  apply cellsL 7
  all_goals as_aux_lemma => decide +kernel

theorem L8 : Sparse.segment (dozenCut 24) 33 33 33 47 8 8 := by
  apply cellsL 8
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.DozenScan
