module

public import SquareFold.PriorityTable
public import SquareFold.DemandTest

/-! Kernel check of the requests closed by the occupied-center and marked-run bounds. -/
@[expose] public section
namespace SquareFold.Middle

def demandGroup : List (Fin 292) := [37,38,44,51,61]
def demandIndex (i : Fin 292) := decide (i ∈ demandGroup)
def afterDemand (i : Fin 292) := afterPriority i && !demandIndex i

set_option maxHeartbeats 5000000 in
theorem demand_table : demandGroup.all (Filters.both demandTest 20) = true := by
  simp only [demandGroup,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' first | apply And.intro | decide +kernel

theorem demand_checked {i : Fin 292} (h : demandIndex i = true) :
    Filters.both demandTest 20 i = true :=
  List.all_eq_true.mp demand_table i (of_decide_eq_true h)

theorem afterDemand_count :
    ((List.finRange 292).filter afterDemand).length = 51 ∧
    ((List.finRange 292).filter fun i => !afterDemand i).length = 241 := by decide +kernel

end SquareFold.Middle
