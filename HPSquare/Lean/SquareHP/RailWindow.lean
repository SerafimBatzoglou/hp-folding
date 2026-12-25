module

public import SquareHP.RailPorts

/-! All eight enlarged anchor boxes lie strictly between a core
    port and the bridge jog on the corresponding side. -/
@[expose] public section
namespace SquareHP.Draw.Board
variable {B : Board} {x t c d : ℤ}

theorem Good.anchor_window (g : B.Good)
    (station : (500*B.Z ≤ t ∧ t ≤ 900*B.Z) ∨ (B.S-900*B.Z ≤ t ∧ t ≤ B.S-500*B.Z))
    (center : t-26*B.w ≤ c ∧ c ≤ t+16*B.w)
    (rad : d ≤ 75*B.Z+2*B.w) (hit : c-d ≤ x ∧ x ≤ c+d) :
    200*B.Z < x ∧ x < B.S-200*B.Z ∧ B.flank x := by
  have := g.fine
  have := g.wide
  have := g.size
  unfold flank jog
  omega

end SquareHP.Draw.Board
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance) {l j : ℕ} {p : Site}

def railMap (l : ℕ) := eastbound (A.plan.railShift l) (A.board.axis l)
def railSites (l : ℕ) := imageRegions (A.railMap l)
  (A.plan.used l (A.s.guards/2) (A.plan.finish l))

theorem station_side (j : ℕ) :
    (500*A.board.Z ≤ A.plan.station j ∧ A.plan.station j ≤ 900*A.board.Z) ∨
    (A.board.S-900*A.board.Z ≤ A.plan.station j ∧ A.plan.station j ≤ A.board.S-500*A.board.Z) := by
  have := A.levels_room
  unfold Size.Plan.station
  rw [A.scale_eq]
  dsimp only [board]
  split_ifs <;> omega

theorem rail_radius (h : Size.Program.Block l) (rail : l ≠ 10) (j : ℕ) :
    (A.plan.z l j:ℤ) = A.board.radius l := by
  rw [A.plan.rail_z h rail,Size.Plan.railRadius,A.scale_eq]
  rfl

theorem rail_box (h : Size.Program.Block l) (rail : l ≠ 10)
    (v : j < A.plan.size.countF l) (a : A.plan.groupBox l j p) :
    A.board.Within l (A.railMap l p) := by
  have d := A.plan.rail_center h rail v
  have l' : l = 4 ∨ l = 16 := by unfold Size.Program.Block at h; omega
  have b : A.board.radius l ≤ 75*A.board.Z := by
    have := A.board_good.size
    unfold Board.radius
    split <;> omega
  have t : (A.plan.size.wNat:ℤ) = A.board.w := rfl
  unfold Size.Plan.groupBox at a
  dsimp only at a
  rw [A.rail_radius h rail,t] at a
  rw [t] at d
  have u := A.board_good.anchor_window (x := (A.railMap l p).1) (A.station_side j) d
    (add_le_add_left b (2*A.board.w)) (by dsimp only [railMap,eastbound]; omega)
  have y := A.board_good.rail_height (p := A.railMap l p) l'
    (.inr ⟨u.2.2,by dsimp only [railMap,eastbound]; omega⟩)
  rw [Board.Within,Board.inset,ite_eq_right rail]
  exact ⟨u.1.le,u.2.1.le,y⟩

end SquareHP.Rails.Instance
