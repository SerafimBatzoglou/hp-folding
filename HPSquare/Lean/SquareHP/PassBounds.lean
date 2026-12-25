module

public import SquareHP.TrainPorts

/-! The entire reserved region of every pass lies above the axial
    approaches to the train. Bound the extreme heights as well. -/
@[expose] public section
namespace SquareHP.Rails.Instance
variable (A : Instance) {i t : ℕ}

theorem levels_room : 10 < A.s.unitZ ∧ 44*A.s.unitZ ≤ A.s.frameY ∧
    A.s.frameY < 45*A.s.unitZ := by
  have := A.s.frame_level
  have := A.s.slack_gap
  have l : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  omega

theorem first_level : A.homeY A.s.m = A.s.passY 1 := by
  simp [homeY,Size.visitAt]

theorem step_up :
    A.s.frameY+10 < A.homeY A.s.m := by
  have := A.levels_room
  have := home_range A.first_object
  omega

theorem away_above (i : ℕ) : A.homeY A.s.m+10 < A.awayY i := by
  rw [A.first_level]
  apply A.s.pass_rise
  unfold away Size.visitAt
  omega

namespace Assignment
variable {A} (P : A.Assignment) {p : Site}

theorem pass_bounds (h : A.s.isPass t) (a : P.PassRegion t p) :
    73*A.s.unitZ < p.2 ∧ p.2 < 100*A.s.unitZ := by
  have := a.upper
  have := A.s.slack_gap
  have := A.s.pass_position h
  have l : 1000*A.s.lambdaZ ≤ A.s.unitZ := A.fixed.scale.fine
  by_cases c : ∃ i ∈ A.objects, P.inColumn i p.1
  · obtain ⟨i,m,k⟩ := c
    have := (P.levels i).2.2.2.1
    have := A.s.lift_range h
    rcases (a.within i m k).1 with u|⟨_,u⟩|⟨_,u⟩
    · omega
    · unfold dip dipY at u
      omega
    unfold visitSpace at u
    omega
  have := a.outside (fun i m g => c ⟨i,m,g⟩)
  omega

theorem first_gap (m : i ∈ A.objects) :
    A.gateL < P.colL i ∧ P.colR i < A.gateR := by
  have := P.gate_room m
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  omega

theorem open_column (m : i ∈ A.objects) (a : P.atVisit i p) :
    A.gateL < p.1 ∧ p.1 < A.gateR := by
  have h := P.first_gap m
  exact ⟨h.1.trans_le a.2.1,lt_of_le_of_lt a.2.2 h.2⟩

end Assignment
end SquareHP.Rails.Instance
