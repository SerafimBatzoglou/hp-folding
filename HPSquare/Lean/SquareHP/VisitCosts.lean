module

public import SquareHP.VisitBox

/-! Estimates for pure P edges outside the adjustable rectangles.
    No occupied edge of a numbered or activated spacer is charged. -/
@[expose] public section
namespace SquareHP.Draw.Visit

def Even (g : Visit) :=
  g.a%2 = 0 ∧ g.b%2 = 0 ∧ g.X%2 = 0 ∧ g.E%2 = 0 ∧ g.W%2 = 0 ∧
  g.h%2 = 0 ∧ g.Y%2 = 0 ∧ g.Z%2 = 0 ∧ g.M%2 = 0

def Budget (g : Visit) (k : ℤ) :=
  g.Z ≤ k ∧ g.b-g.a ≤ 1000*k ∧ 86*g.Z < g.h ∧ g.Y < 100*g.Z

variable {g : Visit} {k : ℤ} {r : ℕ}

theorem Even.outside (q : g.Even) (r : ℕ) :
    g.inCost r % 2 = 0 ∧ g.approachCost r % 2 = 0 ∧ g.outCost % 2 = 0 := by
  unfold Even at q
  unfold inCost approachCost outCost arrivalCost entryCost lower upper
  omega

theorem Budget.outside (q : g.Budget k) (v : g.Valid) (i : r ≤ 4) :
    (g.inCost r:ℤ) ≤ 1100*k ∧ (g.approachCost r:ℤ) ≤ 1100*k ∧
      (g.outCost:ℤ) ≤ 1100*k := by
  unfold Budget at q
  unfold Valid at v
  unfold inCost approachCost outCost arrivalCost entryCost lower upper
  omega

end SquareHP.Draw.Visit
