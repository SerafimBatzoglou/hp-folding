module

public import SquareFold.ClosePrefix

/-! Two clusters of represented midpoints under the odd-target test. -/
@[expose] public section
namespace SquareFold.Swing.CloseWindows
variable {x y : ℕ → ℕ}
set_option maxHeartbeats 8500000
set_option Elab.async false

private theorem gap16_5_5 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 4 = x 0) (second : x 7 = x 5) : False := by
  have := (p.two 11 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 11 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 10 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 3 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 1 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 1 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 1 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 16 (by decide)
  have := p.interleave 15 (by decide)
  have := p.interleave 14 (by decide)
  have := p.next 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 11 (by decide)
  have := p.interleave 11 (by decide)
  have := p.one 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.one 8 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 7 (by decide)
  have := p.interleave 7 (by decide)
  have := p.interleave 5 (by decide)
  have := p.one 4 (by decide)
  have := p.interleave 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_5_6 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 4 = x 0) (second : x 8 = x 6) : False := by
  have := (p.two 10 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 2 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 2 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 2 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 16 (by decide)
  have := p.interleave 15 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 11 (by decide)
  have := p.interleave 11 (by decide)
  have := p.next 10 (by decide)
  have := p.interleave 9 (by decide)
  have := p.one 8 (by decide)
  have := p.interleave 8 (by decide)
  have := p.next 6 (by decide)
  have := p.interleave 6 (by decide)
  have := p.interleave 5 (by decide)
  have := p.interleave 4 (by decide)
  have := p.one 3 (by decide)
  have := p.next 3 (by decide)
  have := p.interleave 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_5_7 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 4 = x 0) (second : x 9 = x 7) : False := by
  have := (p.two 11 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 10 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 1 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 2 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 16 (by decide)
  have := p.interleave 14 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 11 (by decide)
  have := p.interleave 11 (by decide)
  have := p.interleave 10 (by decide)
  have := p.one 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.next 8 (by decide)
  have := p.interleave 7 (by decide)
  have := p.interleave 4 (by decide)
  have := p.one 3 (by decide)
  have := p.next 3 (by decide)
  have := p.interleave 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_5_8 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 4 = x 0) (second : x 10 = x 8) : False := by
  have := (p.two 10 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 1 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 3 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 3 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 3 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 1 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 16 (by decide)
  have := p.interleave 15 (by decide)
  have := p.interleave 14 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 10 (by decide)
  have := p.interleave 10 (by decide)
  have := p.next 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 8 (by decide)
  have := p.interleave 6 (by decide)
  have := p.next 5 (by decide)
  have := p.interleave 5 (by decide)
  have := p.one 4 (by decide)
  have := p.interleave 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_5_9 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 4 = x 0) (second : x 11 = x 9) : False := by
  have := (p.two 11 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 1 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 16 (by decide)
  have := p.interleave 15 (by decide)
  have := p.interleave 14 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 11 (by decide)
  have := p.interleave 11 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 8 (by decide)
  have := p.next 6 (by decide)
  have := p.interleave 6 (by decide)
  have := p.one 5 (by decide)
  have := p.interleave 5 (by decide)
  have := p.one 4 (by decide)
  have := p.interleave 4 (by decide)
  have := p.next 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_5_10 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 4 = x 0) (second : x 12 = x 10) : False := by
  have := (p.two 7 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 2 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 16 (by decide)
  have := p.next 14 (by decide)
  have := p.interleave 14 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.interleave 10 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 7 (by decide)
  have := p.one 6 (by decide)
  have := p.interleave 6 (by decide)
  have := p.interleave 5 (by decide)
  have := p.one 4 (by decide)
  have := p.next 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_5_11 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 4 = x 0) (second : x 13 = x 11) : False := by
  have := (p.two 10 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 16 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.next 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.interleave 11 (by decide)
  have := p.interleave 10 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 7 (by decide)
  have := p.interleave 6 (by decide)
  have := p.one 5 (by decide)
  have := p.next 5 (by decide)
  have := p.interleave 5 (by decide)
  have := p.one 4 (by decide)
  have := p.next 3 (by decide)
  have := p.interleave 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_5_12 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 4 = x 0) (second : x 14 = x 12) : False := by
  have := (p.two 9 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 3 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 3 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 16 (by decide)
  have := p.interleave 15 (by decide)
  have := p.interleave 14 (by decide)
  have := p.next 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 11 (by decide)
  have := p.next 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.one 8 (by decide)
  have := p.interleave 8 (by decide)
  have := p.interleave 7 (by decide)
  have := p.interleave 6 (by decide)
  have := p.one 4 (by decide)
  have := p.interleave 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_5_13 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 4 = x 0) (second : x 15 = x 13) : False := by
  have := (p.two 9 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 3 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 16 (by decide)
  have := p.interleave 15 (by decide)
  have := p.next 14 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.interleave 11 (by decide)
  have := p.next 10 (by decide)
  have := p.one 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.one 8 (by decide)
  have := p.interleave 8 (by decide)
  have := p.next 7 (by decide)
  have := p.next 6 (by decide)
  have := p.one 5 (by decide)
  have := p.interleave 5 (by decide)
  have := p.one 4 (by decide)
  have := p.interleave 4 (by decide)
  have := p.next 3 (by decide)
  have := p.interleave 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

theorem gap16_5 {i : ℕ} (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 4 = x 0) (lo : 5 ≤ i) (hi : i ≤ 13)
    (second : x (i+2) = x i) : False := by
  have : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gap16_5_5 p total start second
  · exact gap16_5_6 p total start second
  · exact gap16_5_7 p total start second
  · exact gap16_5_8 p total start second
  · exact gap16_5_9 p total start second
  · exact gap16_5_10 p total start second
  · exact gap16_5_11 p total start second
  · exact gap16_5_12 p total start second
  · exact gap16_5_13 p total start second

end SquareFold.Swing.CloseWindows
