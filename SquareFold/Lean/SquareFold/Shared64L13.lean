module

public import SquareFold.Shared64L12

@[expose] public section
namespace SquareFold.Middle.SharedScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L13 : Direct.segment (sharedCut 23) 31 31 32 23 13 13 := by
  apply cellsL
  all_goals apply Sparse.part_cover
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.SharedScan
