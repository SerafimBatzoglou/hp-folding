module

public import SquareFold.OverlapTable

/-! A single interval and flag test. The lower end of the range
of a flag count is zero. Both endpoint comparisons are necessary. -/
@[expose] public section
namespace SquareFold.Middle

def surplusCap (J : ℤ) := 23 + root (529-12*J)

def flagCap (R : ℤ) := 1 + root (1+max 0 (R/2))

def surplusTest : Filters.Test := fun m N L T b a =>
  let J := j m N L T b a
  let U := surplusCap J
  decide (529 < 12*J ∨ 4*U < v L T b a) ||
    (decide (b < a) && allBetween 0 (flagCap (12*U-3*J)) fun i =>
      let t := -2*(v L T b a-4*U-2*(N-a))
      decide (t < expense (N-a) (L-b) (2*b-L) i 0 ∧
              t < expense (N-a) (L-b) (2*b-L) i i))

def surplusGroup : List (Fin 292) := [
  66,75,84,85,93,94,102,111,112,120,121,129,130,138,139,147,148,157,159]

def surplusIndex (i : Fin 292) := decide (i ∈ surplusGroup)
def pending (i : Fin 292) := profilesLeft i && !surplusIndex i

set_option maxHeartbeats 1200000 in
theorem surplus_table : surplusGroup.all (Filters.both surplusTest 15) = true := by
  simp only [surplusGroup,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' first | apply And.intro | decide +kernel

theorem surplus_checked {i : Fin 292} (h : surplusIndex i = true) :
    Filters.both surplusTest 15 i = true :=
  List.all_eq_true.mp surplus_table i (of_decide_eq_true h)

theorem pending_count :
    ((List.finRange 292).filter pending).length = 101 ∧
    ((List.finRange 292).filter fun i => !pending i).length = 191 := by decide +kernel

end SquareFold.Middle
