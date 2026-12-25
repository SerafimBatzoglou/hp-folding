module

public import SquareFold.Final61L10

@[expose] public section
namespace SquareFold.Middle.FinalScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L11 : Direct.segment (finalCut 22) 30 30 30 22 11 11 := by
  apply cellsL
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.FinalScan
