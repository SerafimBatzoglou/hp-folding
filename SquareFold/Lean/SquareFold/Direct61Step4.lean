module

public import SquareFold.Direct61Step3

@[expose] public section
namespace SquareFold.Middle.Direct
set_option Elab.async false
set_option maxHeartbeats 32000000

theorem unit22_27 : plain 30 30 30 22 22 27 = true := by
  apply divide
  all_goals as_aux_lemma => decide +kernel

theorem unit22_28 : plain 30 30 30 22 22 28 = true := by
  apply divide
  all_goals as_aux_lemma => decide +kernel

theorem unit22_29 : plain 30 30 30 22 22 29 = true := by
  apply divide
  all_goals as_aux_lemma => decide +kernel

theorem unit22_30 : plain 30 30 30 22 22 30 = true := by
  apply divide
  all_goals as_aux_lemma => decide +kernel

theorem unit23_23 : plain 30 30 30 22 23 23 = true := by
  apply divide
  all_goals as_aux_lemma => decide +kernel

theorem unit23_24 : plain 30 30 30 22 23 24 = true := by
  apply divide
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.Direct
