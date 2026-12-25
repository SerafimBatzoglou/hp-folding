module

public import SquareFold.Final61L13

@[expose] public section
namespace SquareFold.Middle.FinalScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L14 : Direct.segment (finalCut 22) 30 30 30 22 14 14 := by
  apply cellsL
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.FinalScan
