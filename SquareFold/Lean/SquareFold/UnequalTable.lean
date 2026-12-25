module

public import SquareFold.DemandTable
public import SquareFold.UnequalTest

/-! Kernel check of the requests closed by separate isolation counts. -/
@[expose] public section
namespace SquareFold.Middle

def unequalGroup : List (Fin 292) := [28,45]
def unequalIndex (i : Fin 292) := decide (i ∈ unequalGroup)
def afterUnequal (i : Fin 292) := afterDemand i && !unequalIndex i

set_option maxHeartbeats 5000000 in
theorem unequal_table : unequalGroup.all (Filters.both unequalTest 20) = true := by
  simp only [unequalGroup,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' first | apply And.intro | decide +kernel

theorem unequal_checked {i : Fin 292} (h : unequalIndex i = true) :
    Filters.both unequalTest 20 i = true :=
  List.all_eq_true.mp unequal_table i (of_decide_eq_true h)

theorem afterUnequal_count :
    ((List.finRange 292).filter afterUnequal).length = 49 ∧
    ((List.finRange 292).filter fun i => !afterUnequal i).length = 243 := by decide +kernel

theorem unequal_list :
    ((List.finRange 292).filter afterUnequal).map Fin.val =
      List.range 28 ++ [29,30,31,32,33,34,35,36,39,40,41,42,43,49,50,52,58,59,68,290,291] :=
  by decide +kernel

end SquareFold.Middle
