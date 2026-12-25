module

public import SquareFold.CloseFirst

/-! Arithmetic consequences of the odd-target interval comparisons. -/
@[expose] public section
namespace SquareFold.Swing
variable {x y : ℕ → ℕ}
set_option Elab.async false
set_option maxHeartbeats 6500000

theorem CloseWindows.g13_17_31 (p : CloseWindows x y 17 12) (total : x 0 + 31 ≤ x 17)
    (empty : x 4 = x 0) :
    False := by
  have := (p.two 10 5 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 5 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 5 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 4 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 3 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 3 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 5 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 3 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 3 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 2 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 17 (by decide)
  have := p.interleave 16 (by decide)
  have := p.interleave 15 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 11 (by decide)
  have := p.one 10 (by decide)
  have := p.interleave 10 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 7 (by decide)
  have := p.interleave 7 (by decide)
  have := p.one 6 (by decide)
  have := p.interleave 6 (by decide)
  have := p.one 4 (by decide)
  have := p.interleave 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

theorem CloseWindows.g13_16_32 (p : CloseWindows x y 16 12) (total : x 0 + 32 ≤ x 16)
    (empty : x 5 = x 0) :
    False := by
  have := (p.two 11 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 3 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 2 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 16 (by decide)
  have := p.interleave 15 (by decide)
  have := p.interleave 14 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.interleave 11 (by decide)
  have := p.interleave 10 (by decide)
  have := p.one 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 7 (by decide)
  have := p.interleave 7 (by decide)
  have := p.interleave 6 (by decide)
  have := p.one 5 (by decide)
  have := p.interleave 5 (by decide)
  have := p.next 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

theorem CloseWindows.g13_16_30 (p : CloseWindows x y 16 12) (total : x 0 + 30 ≤ x 16)
    (empty : x 6 = x 0) :
    False := by
  have := (p.two 9 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 2 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 16 (by decide)
  have := p.interleave 15 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 11 (by decide)
  have := p.interleave 11 (by decide)
  have := p.one 10 (by decide)
  have := p.interleave 10 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 7 (by decide)
  have := p.one 6 (by decide)
  have := p.interleave 6 (by decide)
  have := p.next 5 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

theorem CloseWindows.g13_15_31 (p : CloseWindows x y 15 12) (total : x 0 + 31 ≤ x 15)
    (empty : x 7 = x 0) :
    False := by
  have := (p.two 9 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 2 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 3 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 2 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 15 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 11 (by decide)
  have := p.interleave 11 (by decide)
  have := p.one 10 (by decide)
  have := p.interleave 10 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 7 (by decide)
  have := p.interleave 7 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

end SquareFold.Swing
