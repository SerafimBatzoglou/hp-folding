module

public import SquareFold.Dozen2L14

@[expose] public section
namespace SquareFold.Middle.DozenScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L15 : Sparse.segment (dozenCut 24) 33 33 33 47 15 15 := by
  apply cellsL 15
  all_goals apply Sparse.part_cover
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.DozenScan
