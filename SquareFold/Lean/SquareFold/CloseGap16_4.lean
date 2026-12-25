module

public import SquareFold.ClosePrefix

/-! Two clusters of represented midpoints under the odd-target test. -/
@[expose] public section
namespace SquareFold.Swing.CloseWindows
variable {x y : ℕ → ℕ}
set_option maxHeartbeats 8500000
set_option Elab.async false

private theorem gap16_4_4 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 3 = x 0) (second : x 7 = x 4) : False := by
  have := (p.two 11 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 10 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 10 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 4 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 1 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 1 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 1 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 1 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 1 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 0 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 16 (by decide)
  have := p.interleave 15 (by decide)
  have := p.next 14 (by decide)
  have := p.interleave 14 (by decide)
  have := p.next 13 (by decide)
  have := p.one 12 (by decide)
  have := p.next 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 11 (by decide)
  have := p.interleave 11 (by decide)
  have := p.interleave 10 (by decide)
  have := p.one 9 (by decide)
  have := p.next 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.next 8 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 7 (by decide)
  have := p.interleave 7 (by decide)
  have := p.next 6 (by decide)
  have := p.interleave 6 (by decide)
  have := p.interleave 4 (by decide)
  have := p.one 3 (by decide)
  have := p.interleave 3 (by decide)
  have := p.next 2 (by decide)
  have := p.interleave 2 (by decide)
  have := p.next 1 (by decide)
  have := p.interleave 1 (by decide)
  have := p.next 0 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_4_5 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 3 = x 0) (second : x 8 = x 5) : False := by
  have := (p.two 9 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 2 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 2 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 16 (by decide)
  have := p.interleave 15 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 10 (by decide)
  have := p.one 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.one 8 (by decide)
  have := p.interleave 8 (by decide)
  have := p.interleave 5 (by decide)
  have := p.interleave 3 (by decide)
  have := p.next 2 (by decide)
  have := p.interleave 2 (by decide)
  have := p.one 1 (by decide)
  have := p.next 1 (by decide)
  have := p.interleave 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_4_6 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 3 = x 0) (second : x 9 = x 6) : False := by
  have := (p.two 10 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 10 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 3 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 16 (by decide)
  have := p.interleave 14 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 11 (by decide)
  have := p.interleave 10 (by decide)
  have := p.one 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.next 8 (by decide)
  have := p.next 6 (by decide)
  have := p.interleave 6 (by decide)
  have := p.interleave 3 (by decide)
  have := p.one 2 (by decide)
  have := p.next 2 (by decide)
  have := p.interleave 2 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_4_7 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 3 = x 0) (second : x 10 = x 7) : False := by
  have := (p.two 10 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 10 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 2 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 3 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 2 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 16 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 11 (by decide)
  have := p.interleave 11 (by decide)
  have := p.one 10 (by decide)
  have := p.interleave 10 (by decide)
  have := p.next 9 (by decide)
  have := p.interleave 7 (by decide)
  have := p.next 5 (by decide)
  have := p.one 3 (by decide)
  have := p.interleave 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_4_8 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 3 = x 0) (second : x 11 = x 8) : False := by
  have := (p.two 11 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 10 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 2 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 2 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 3 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 3 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 3 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 3 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 2 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 2 3 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 2 3 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 16 (by decide)
  have := p.next 14 (by decide)
  have := p.interleave 14 (by decide)
  have := p.next 13 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.next 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 11 (by decide)
  have := p.interleave 11 (by decide)
  have := p.next 10 (by decide)
  have := p.interleave 10 (by decide)
  have := p.next 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 8 (by decide)
  have := p.interleave 6 (by decide)
  have := p.next 5 (by decide)
  have := p.interleave 5 (by decide)
  have := p.one 4 (by decide)
  have := p.next 4 (by decide)
  have := p.interleave 4 (by decide)
  have := p.one 3 (by decide)
  have := p.interleave 3 (by decide)
  have := p.next 2 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_4_9 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 3 = x 0) (second : x 12 = x 9) : False := by
  have := (p.two 6 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 3 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 3 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 16 (by decide)
  have := p.interleave 14 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 6 (by decide)
  have := p.one 5 (by decide)
  have := p.one 3 (by decide)
  have := p.interleave 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_4_10 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 3 = x 0) (second : x 13 = x 10) : False := by
  have := (p.two 8 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 2 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 2 2 10 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 16 (by decide)
  have := p.one 12 (by decide)
  have := p.next 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 6 (by decide)
  have := p.interleave 6 (by decide)
  have := p.one 5 (by decide)
  have := p.interleave 5 (by decide)
  have := p.next 4 (by decide)
  have := p.interleave 4 (by decide)
  have := p.one 3 (by decide)
  have := p.interleave 3 (by decide)
  have := p.next 2 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_4_11 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 3 = x 0) (second : x 14 = x 11) : False := by
  have := (p.two 10 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 3 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 3 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 3 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 2 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 16 (by decide)
  have := p.interleave 15 (by decide)
  have := p.interleave 14 (by decide)
  have := p.next 13 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.next 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.interleave 11 (by decide)
  have := p.interleave 10 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 7 (by decide)
  have := p.interleave 7 (by decide)
  have := p.interleave 5 (by decide)
  have := p.one 3 (by decide)
  have := p.interleave 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap16_4_12 (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 3 = x 0) (second : x 15 = x 12) : False := by
  have := (p.two 9 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 4 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 7 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 3 7 6 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 2 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 16 (by decide)
  have := p.interleave 15 (by decide)
  have := p.next 14 (by decide)
  have := p.interleave 14 (by decide)
  have := p.next 13 (by decide)
  have := p.one 12 (by decide)
  have := p.next 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.interleave 11 (by decide)
  have := p.next 10 (by decide)
  have := p.interleave 10 (by decide)
  have := p.next 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.one 8 (by decide)
  have := p.next 8 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 7 (by decide)
  have := p.interleave 7 (by decide)
  have := p.interleave 5 (by decide)
  have := p.one 4 (by decide)
  have := p.interleave 4 (by decide)
  have := p.one 3 (by decide)
  have := p.interleave 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

theorem gap16_4 {i : ℕ} (p : CloseWindows x y 16 12) (total : x 0 + 31 ≤ x 16)
    (start : x 3 = x 0) (lo : 4 ≤ i) (hi : i ≤ 12)
    (second : x (i+3) = x i) : False := by
  have : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gap16_4_4 p total start second
  · exact gap16_4_5 p total start second
  · exact gap16_4_6 p total start second
  · exact gap16_4_7 p total start second
  · exact gap16_4_8 p total start second
  · exact gap16_4_9 p total start second
  · exact gap16_4_10 p total start second
  · exact gap16_4_11 p total start second
  · exact gap16_4_12 p total start second

end SquareFold.Swing.CloseWindows
