module

public import SquareFold.FlagScreen

/-! Explicit indices partition the remaining arithmetic checks.
The list itself carries no assertion of correctness. -/
@[expose] public section
namespace SquareFold.Middle

def group : List (Fin 292) := [
  95,107,116,122,125,131,134,140,143,151,152,160,161,167,169,170,172,
  178,179,187,188,190,196,197,198,199,206,207,208,216,217,226,237,246]

def extra (i : Fin 292) := decide (i ∈ group)
def detailed (i : Fin 292) := !(easy i || extra i)

set_option maxHeartbeats 800000 in
theorem verified : group.all pairTest = true := by
  simp only [group,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' first | apply And.intro | decide +kernel

theorem passes {i : Fin 292} (h : extra i = true) : pairTest i = true :=
  List.all_eq_true.mp verified i (of_decide_eq_true h)

theorem extra_count : ((List.finRange 292).filter extra).length = 34 := by decide +kernel

theorem detailed_count : ((List.finRange 292).filter detailed).length = 136 := by
  decide +kernel

end SquareFold.Middle
