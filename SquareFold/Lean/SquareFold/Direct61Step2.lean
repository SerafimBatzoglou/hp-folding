module

public import SquareFold.Direct61Step1

@[expose] public section
namespace SquareFold.Middle.Direct
set_option Elab.async false
set_option maxHeartbeats 32000000

theorem unit22_22 : plain 30 30 30 22 22 22 = true := by
  apply divide
  all_goals as_aux_lemma => decide +kernel

theorem unit22_23 : plain 30 30 30 22 22 23 = true := by
  apply divide
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.Direct
