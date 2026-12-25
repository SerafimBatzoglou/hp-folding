module

public import SquareFold.Direct61Step2

@[expose] public section
namespace SquareFold.Middle.Direct
set_option Elab.async false
set_option maxHeartbeats 32000000

theorem unit22_24 : plain 30 30 30 22 22 24 = true := by
  apply divide
  all_goals as_aux_lemma => decide +kernel

theorem unit22_25 : plain 30 30 30 22 22 25 = true := by
  apply divide
  all_goals as_aux_lemma => decide +kernel

theorem unit22_26 : plain 30 30 30 22 22 26 = true := by
  apply divide
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.Direct
