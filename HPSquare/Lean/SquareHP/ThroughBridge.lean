module

public import SquareHP.ThroughCore

/-! Realize the whole single spacer on each bridge from one
    guard to the other, including the two side approaches. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance) {i : ℕ}

def bridgePath (i : ℕ) (p : Site) :=
  (A.board.ingress i 0 p ∨ A.board.bridgeSites i p) ∨ A.board.egress i 0 p

theorem through_bridge (h : i = 9 ∨ i = 15) :
    Run (0,i) (A.board.S,i) (A.plan.program.intra i A.s.baseLink+1) (A.bridgePath i) ∧
    ∀ p, A.bridgePath i p → A.board.slab i 0 p := by
  have f : Board.Fits i 0 := .inr ⟨h,rfl⟩
  have g := A.board_good
  obtain ⟨c,m⟩ := A.bridge_core h
  have u := (g.left_run f).connect c (by
    intro p a b
    have t := g.ingress_room f a
    exact t.2.2.2.2 (le_antisymm t.2.1 (m p b).1))
  have v := u.connect (g.right_run f) (by
    intro p a b
    rcases a with a|a
    · exact (g.sides_apart f f a b).elim
    have t := g.egress_room f b
    exact t.2.2.2.2 (le_antisymm (m p a).2.1 t.1))
  rw [A.bridge_cost h] at v
  refine ⟨v,?_⟩
  intro p a
  apply g.slab_of f
  exact Or.imp (Or.imp id (m p)) id a

end SquareHP.Rails.Instance
