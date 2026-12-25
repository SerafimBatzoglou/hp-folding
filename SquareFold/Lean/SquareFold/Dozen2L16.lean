module

public import SquareFold.Dozen2L15

@[expose] public section
namespace SquareFold.Middle.DozenScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L16 : Sparse.segment (dozenCut 24) 33 33 33 47 16 16 := by
  apply cellsL 16
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.DozenScan
