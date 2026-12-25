module

public import SquareFold.MatrixScore

/-! Three finer requests excluded by the isolated-site correction. -/
@[expose] public section
namespace SquareFold.Middle

def corrected (J : ℤ) := min (adjusted J) (24 + root (612-12*J))

def overlapTest : Filters.Test := fun m N L T b a =>
  let J := j m N L T b a
  decide (612 < 12*J) || Filters.noFlags N L T b a (corrected J)

def overlapGroup : List (Fin 292) := [114,150,168]
def overlapIndex (i : Fin 292) := decide (i ∈ overlapGroup)
def profilesLeft (i : Fin 292) := finer i && !overlapIndex i

set_option maxHeartbeats 800000 in
theorem overlap_table : overlapGroup.all (Filters.both overlapTest 13) = true := by
  simp only [overlapGroup,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' first | apply And.intro | decide +kernel

theorem overlap_checked {i : Fin 292} (h : overlapIndex i = true) :
    Filters.both overlapTest 13 i = true :=
  List.all_eq_true.mp overlap_table i (of_decide_eq_true h)

theorem profiles_count :
    ((List.finRange 292).filter profilesLeft).length = 120 ∧
    ((List.finRange 292).filter fun i => !profilesLeft i).length = 172 := by decide +kernel

end SquareFold.Middle
