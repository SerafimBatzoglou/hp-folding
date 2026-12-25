module

public import SquareFold.CloseFirst

/-! Arithmetic consequences of the odd-target interval comparisons. -/
@[expose] public section
namespace SquareFold.Swing
variable {x y : ℕ → ℕ}
set_option Elab.async false
set_option maxHeartbeats 6500000

theorem CloseWindows.g13_17_30 (p : CloseWindows x y 17 12) (total : x 0 + 30 ≤ x 17)
    (empty : x 5 = x 0) :
    False := by
  have := (p.two 9 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 4 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 4 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 3 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 17 (by decide)
  have := p.interleave 15 (by decide)
  have := p.interleave 14 (by decide)
  have := p.one 12 (by decide)
  have := p.next 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 10 (by decide)
  have := p.interleave 10 (by decide)
  have := p.one 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.one 8 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 7 (by decide)
  have := p.interleave 7 (by decide)
  have := p.one 5 (by decide)
  have := p.interleave 5 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

end SquareFold.Swing
