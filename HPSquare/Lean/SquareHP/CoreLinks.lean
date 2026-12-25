module

public import SquareHP.BridgeBands

/-! Match all approach lengths to the printed spacers. Rows 9 and
    15 have one long spacer each, with the two approaches included. -/
@[expose] public section
namespace SquareHP.Draw.Board
def linkCost (B : Board) (l : ℕ) := (B.inset l+B.lift l).toNat

end SquareHP.Draw.Board
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance) {l : ℕ}

theorem link_cost (h : Size.Program.Block l) : A.board.linkCost l = A.plan.link l := by
  have z := A.scale_eq
  rcases h with rfl|rfl|rfl <;>
    norm_num [Board.linkCost,Board.inset,Board.lift,board,Size.Plan.link,
      show A.plan.size = A.s by rfl] <;> omega

theorem link_ticks (h : Size.Program.Block l) (r : ℕ) :
    A.plan.timer l r (A.s.baseLink+1) =
      A.plan.timer l r A.s.baseLink+A.board.linkCost l ∧
    A.plan.timer l r (A.plan.finish l+1) =
      A.plan.timer l r (A.plan.finish l)+A.board.linkCost l := by
  have a := A.plan.list_link l r
  rw [A.link_cost h,A.plan.timer_next,A.plan.timer_next]
  exact ⟨congrArg _ a.1,congrArg _ a.2⟩

theorem bridge_cost (h : l = 9 ∨ l = 15) :
    A.board.linkCost l+A.board.bridgeCost l+A.board.linkCost l =
      A.plan.program.intra l A.s.baseLink := by
  have z := A.scale_eq
  have w := A.plan.S_lower
  change _ = A.plan.intra l A.s.baseLink
  rcases h with rfl|rfl <;>
    norm_num [Board.linkCost,Board.inset,Board.lift,Board.bridgeCost,board,Size.Plan.intra,
      Size.Plan.bridge,show A.plan.size = A.s by rfl] <;> omega

theorem bridge_core (h : l = 9 ∨ l = 15) :
    Run (A.board.west l 0) (A.board.east l 0) (A.board.bridgeCost l+1) (A.board.bridgeSites l) ∧
      ∀ p, A.board.bridgeSites l p → A.board.Within l p :=
  A.board_good.bridge h

end SquareHP.Rails.Instance
