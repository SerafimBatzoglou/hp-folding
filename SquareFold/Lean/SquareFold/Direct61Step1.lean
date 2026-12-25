module

public import SquareFold.DirectDivide

@[expose] public section
namespace SquareFold.Middle.Direct
set_option Elab.async false
set_option maxHeartbeats 32000000

theorem unit20_20 : plain 30 30 30 22 20 20 = true := by
  apply divide
  all_goals as_aux_lemma => decide +kernel

theorem unit21_21 : plain 30 30 30 22 21 21 = true := by
  apply divide
  all_goals as_aux_lemma => decide +kernel

end SquareFold.Middle.Direct
