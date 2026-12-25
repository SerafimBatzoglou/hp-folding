module

public import SquareFold.ClosePrefix

/-! Two clusters of represented midpoints under the odd-target test. -/
@[expose] public section
namespace SquareFold.Swing.CloseWindows
variable {x y : ℕ → ℕ}
set_option maxHeartbeats 8500000
set_option Elab.async false

private theorem gap15_7_7 (p : CloseWindows x y 15 12) (total : x 0 + 32 ≤ x 15)
    (start : x 6 = x 0) (second : x 8 = x 7) : False := by
  have := (p.two 10 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 10 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 15 (by decide)
  have := p.interleave 14 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 11 (by decide)
  have := p.interleave 11 (by decide)
  have := p.interleave 10 (by decide)
  have := p.one 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.one 8 (by decide)
  have := p.interleave 8 (by decide)
  have := p.interleave 7 (by decide)
  have := p.one 6 (by decide)
  have := p.interleave 6 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap15_7_8 (p : CloseWindows x y 15 12) (total : x 0 + 32 ≤ x 15)
    (start : x 6 = x 0) (second : x 9 = x 8) : False := by
  have := (p.two 10 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 3 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 2 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 3 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 15 (by decide)
  have := p.interleave 14 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.one 11 (by decide)
  have := p.one 10 (by decide)
  have := p.interleave 10 (by decide)
  have := p.one 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 8 (by decide)
  have := p.interleave 7 (by decide)
  have := p.interleave 6 (by decide)
  have := p.one 5 (by decide)
  have := p.next 5 (by decide)
  have := p.interleave 5 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap15_7_9 (p : CloseWindows x y 15 12) (total : x 0 + 32 ≤ x 15)
    (start : x 6 = x 0) (second : x 10 = x 9) : False := by
  have := (p.two 10 3 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 10 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 3 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 2 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 15 (by decide)
  have := p.interleave 14 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.interleave 11 (by decide)
  have := p.one 10 (by decide)
  have := p.interleave 10 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 8 (by decide)
  have := p.interleave 7 (by decide)
  have := p.one 6 (by decide)
  have := p.interleave 6 (by decide)
  have := p.next 5 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap15_7_10 (p : CloseWindows x y 15 12) (total : x 0 + 32 ≤ x 15)
    (start : x 6 = x 0) (second : x 11 = x 10) : False := by
  have := (p.two 11 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 3 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 15 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 11 (by decide)
  have := p.interleave 11 (by decide)
  have := p.interleave 10 (by decide)
  have := p.one 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 7 (by decide)
  have := p.interleave 7 (by decide)
  have := p.one 6 (by decide)
  have := p.interleave 6 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap15_7_11 (p : CloseWindows x y 15 12) (total : x 0 + 32 ≤ x 15)
    (start : x 6 = x 0) (second : x 12 = x 11) : False := by
  have := (p.two 10 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 3 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 2 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 15 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.interleave 11 (by decide)
  have := p.interleave 9 (by decide)
  have := p.one 8 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 7 (by decide)
  have := p.interleave 7 (by decide)
  have := p.interleave 6 (by decide)
  have := p.one 5 (by decide)
  have := p.next 5 (by decide)
  have := p.interleave 5 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap15_7_12 (p : CloseWindows x y 15 12) (total : x 0 + 32 ≤ x 15)
    (start : x 6 = x 0) (second : x 13 = x 12) : False := by
  have := (p.two 9 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 3 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 2 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 2 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 15 (by decide)
  have := p.interleave 14 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.one 11 (by decide)
  have := p.interleave 11 (by decide)
  have := p.one 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 7 (by decide)
  have := p.one 6 (by decide)
  have := p.interleave 6 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap15_7_13 (p : CloseWindows x y 15 12) (total : x 0 + 32 ≤ x 15)
    (start : x 6 = x 0) (second : x 14 = x 13) : False := by
  have := (p.two 10 3 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 3 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 15 (by decide)
  have := p.interleave 14 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.interleave 11 (by decide)
  have := p.one 10 (by decide)
  have := p.interleave 10 (by decide)
  have := p.one 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 7 (by decide)
  have := p.one 6 (by decide)
  have := p.interleave 6 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

theorem gap15_7 {i : ℕ} (p : CloseWindows x y 15 12) (total : x 0 + 32 ≤ x 15)
    (start : x 6 = x 0) (lo : 7 ≤ i) (hi : i ≤ 13)
    (second : x (i+1) = x i) : False := by
  have : i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gap15_7_7 p total start second
  · exact gap15_7_8 p total start second
  · exact gap15_7_9 p total start second
  · exact gap15_7_10 p total start second
  · exact gap15_7_11 p total start second
  · exact gap15_7_12 p total start second
  · exact gap15_7_13 p total start second

end SquareFold.Swing.CloseWindows
