module

public import SquareFold.Mixed64R8

@[expose] public section
namespace SquareFold.Middle.MixedScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R9 : Direct.segment (mixCut 23) 31 32 31 23 9 9 := by
  apply cellsR
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.MixedScan
