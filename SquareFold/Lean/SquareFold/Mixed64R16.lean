module

public import SquareFold.Mixed64R15

@[expose] public section
namespace SquareFold.Middle.MixedScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R16 : Direct.segment (mixCut 23) 31 32 31 23 16 16 := by
  apply cellsR
  all_goals apply Sparse.part_cover
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.MixedScan
