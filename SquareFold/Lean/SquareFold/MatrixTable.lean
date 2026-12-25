module

public import SquareFold.DirectedTable

/-! Entries whose two actual matrices suffice, without any flag
estimate. The new list is a subset of the older flag groups. -/
@[expose] public section
namespace SquareFold.Middle

def matrixTest : Filters.Test := fun m N L T b a =>
  let J := j m N L T b a
  decide (729 < 12*J ∨ 4*adjusted J < v L T b a)

def matrixGroup : List (Fin 292) := [77,95,107,116,125,134,151,160,172,198,207]
def matrices (i : Fin 292) := decide (i ∈ matrixGroup)
def basic (i : Fin 292) := easy i || matrices i
def needsFlag (i : Fin 292) := !basic i && !finer i

set_option maxHeartbeats 800000 in
theorem matrix_table : matrixGroup.all (Filters.both matrixTest 13) = true := by
  simp only [matrixGroup,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' first | apply And.intro | decide +kernel

theorem matrix_checked {i : Fin 292} (h : matrices i = true) :
    Filters.both matrixTest 13 i = true :=
  List.all_eq_true.mp matrix_table i (of_decide_eq_true h)

theorem matrix_group {i : Fin 292} (h : matrices i = true) : finer i = false := by
  have all : matrixGroup.all (fun j => !finer j) = true := by decide +kernel
  simpa using List.all_eq_true.mp all i (of_decide_eq_true h)

theorem basic_count : ((List.finRange 292).filter basic).length = 133 := by decide +kernel
theorem flag_left : ((List.finRange 292).filter needsFlag).length = 36 := by decide +kernel

end SquareFold.Middle
