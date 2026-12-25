module

public import SquareFold.RunTable
public import SquareFold.DeepTest

/-! Use the sharper budget with three more levels of interval splitting.
The remaining index set is checked up to its largest target. -/
@[expose] public section
namespace SquareFold.Middle

def deepGroup : List (Fin 292) := [89,90,98,99,108,137]
def deepIndex (i : Fin 292) := decide (i ∈ deepGroup)
def afterDepth (i : Fin 292) := afterRuns i && !deepIndex i

set_option maxHeartbeats 3000000 in
theorem deep_table : deepGroup.all (Filters.both deepTest 18) = true := by
  simp only [deepGroup,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' first | apply And.intro | decide +kernel

theorem deep_checked {i : Fin 292} (h : deepIndex i = true) :
    Filters.both deepTest 18 i = true :=
  List.all_eq_true.mp deep_table i (of_decide_eq_true h)

theorem afterDepth_count :
    ((List.finRange 292).filter afterDepth).length = 75 ∧
    ((List.finRange 292).filter fun i => !afterDepth i).length = 217 := by decide +kernel

theorem depth_cut : (List.finRange 292).all (fun i =>
    !afterDepth i || decide ((entry i).2 ≤ 110)) = true := by decide +kernel

theorem depth_target {i : Fin 292} (big : 111 ≤ (entry i).2) : afterDepth i = false := by
  have h := List.all_eq_true.mp depth_cut i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact h.resolve_right (by omega)

end SquareFold.Middle
