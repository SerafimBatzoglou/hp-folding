module

public import SquareFold.Filters
public import SquareFold.Directional
public import SquareFold.FlagTable

/-! The requests resolved by the stronger directed product. -/
@[expose] public section
namespace SquareFold.Middle

def directedTest : Filters.Test := fun m N L T b a =>
  let J := j m N L T b a
  decide (729 < 12*J) || Filters.noFlags N L T b a (adjusted J)

def directedGroup : List (Fin 292) := [
  77,86,87,96,104,105,113,123,132,141,149,158,177]

def directed (i : Fin 292) := decide (i ∈ directedGroup)
def finer (i : Fin 292) := detailed i && !directed i

set_option maxHeartbeats 800000 in
theorem directedTable : directedGroup.all (Filters.both directedTest 13) = true := by
  simp only [directedGroup,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' first | apply And.intro | decide +kernel

theorem directedCoverage {i : Fin 292} (h : directed i = true) :
    Filters.both directedTest 13 i = true :=
  List.all_eq_true.mp directedTable i (of_decide_eq_true h)

theorem directed_count : ((List.finRange 292).filter directed).length = 13 := by decide +kernel
theorem finer_count : ((List.finRange 292).filter finer).length = 123 := by decide +kernel

end SquareFold.Middle
