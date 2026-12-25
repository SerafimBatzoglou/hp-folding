module

public import SquareFold.Dozen2L10

@[expose] public section
namespace SquareFold.Middle.DozenScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L11 : Sparse.segment (dozenCut 24) 33 33 33 47 11 11 := by
  apply cellsL 11
  all_goals apply Sparse.part_cover
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.DozenScan
