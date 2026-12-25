module

public import SquareFold.DeepTable
public import SquareFold.PriorityTest

/-! Kernel check of the requests closed by prioritizing doubles. -/
@[expose] public section
namespace SquareFold.Middle

def priorityGroup : List (Fin 292) := [
  46,47,53,54,55,56,60,62,63,65,69,70,71,72,78,79,80,81,88]
def priorityIndex (i : Fin 292) := decide (i ∈ priorityGroup)
def afterPriority (i : Fin 292) := afterDepth i && !priorityIndex i

set_option maxHeartbeats 8000000 in
theorem priority_table : priorityGroup.all (Filters.both priorityTest 20) = true := by
  simp only [priorityGroup,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' first | apply And.intro | decide +kernel

theorem priority_checked {i : Fin 292} (h : priorityIndex i = true) :
    Filters.both priorityTest 20 i = true :=
  List.all_eq_true.mp priority_table i (of_decide_eq_true h)

theorem afterPriority_count :
    ((List.finRange 292).filter afterPriority).length = 56 ∧
    ((List.finRange 292).filter fun i => !afterPriority i).length = 236 := by decide +kernel

theorem priority_cut : (List.finRange 292).all (fun i =>
    !afterPriority i || decide ((entry i).2 ≤ 90)) = true := by decide +kernel

theorem priority_target {i : Fin 292} (big : 91 ≤ (entry i).2) : afterPriority i = false := by
  have h := List.all_eq_true.mp priority_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end SquareFold.Middle
