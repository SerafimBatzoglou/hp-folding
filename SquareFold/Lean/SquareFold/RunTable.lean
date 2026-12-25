module

public import SquareFold.RunTest

/-! The proposed list from direct count loops is checked in Lean. -/
@[expose] public section
namespace SquareFold.Middle

def runGroup : List (Fin 292) := [
  48,57,64,67,73,74,76,82,83,91,92,100,101,103,109,110,118,119,127,128]

def runIndex (i : Fin 292) := decide (i ∈ runGroup)
def afterRuns (i : Fin 292) := pending i && !runIndex i

set_option maxHeartbeats 4000000 in
theorem run_table : runGroup.all (Filters.both runTest 15) = true := by
  simp only [runGroup,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' first | apply And.intro | decide +kernel

theorem run_checked {i : Fin 292} (h : runIndex i = true) :
    Filters.both runTest 15 i = true :=
  List.all_eq_true.mp run_table i (of_decide_eq_true h)

theorem afterRuns_count :
    ((List.finRange 292).filter afterRuns).length = 81 ∧
    ((List.finRange 292).filter fun i => !afterRuns i).length = 211 := by decide +kernel

end SquareFold.Middle
