module

public import SquareFold.MatrixTable

/-! Test the larger of the two counts of edges touching centers.
In a failing cell with positive directed charge D and a > b,
that count is at least ceil(D/8). -/
@[expose] public section
namespace SquareFold.Middle

def spacedTest : Filters.Test := fun m N L T b a =>
  let J := j m N L T b a
  let P := (v L T b a + 7)/8
  matrixTest m N L T b a ||
    decide (b < a ∧ 6 ≤ P ∧ 3*(12*adjusted J-3*J) < 5*P^2-18*P)

def spacedGroup : List (Fin 292) := [86,190,237]
def spaced (i : Fin 292) := decide (i ∈ spacedGroup)
def covered (i : Fin 292) := basic i || spaced i
def flagRest (i : Fin 292) := !covered i && !finer i

set_option maxHeartbeats 800000 in
theorem spaced_table : spacedGroup.all (Filters.both spacedTest 13) = true := by
  simp only [spacedGroup,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' first | apply And.intro | decide +kernel

theorem spaced_checked {i : Fin 292} (h : spaced i = true) :
    Filters.both spacedTest 13 i = true :=
  List.all_eq_true.mp spaced_table i (of_decide_eq_true h)

theorem spaced_group {i : Fin 292} (h : spaced i = true) : finer i = false := by
  have all : spacedGroup.all (fun j => !finer j) = true := by decide +kernel
  simpa using List.all_eq_true.mp all i (of_decide_eq_true h)

theorem covered_count : ((List.finRange 292).filter covered).length = 136 := by decide +kernel
theorem rest_count : ((List.finRange 292).filter flagRest).length = 33 := by decide +kernel

end SquareFold.Middle
