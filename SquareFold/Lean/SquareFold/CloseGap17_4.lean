module

public import SquareFold.ClosePrefix

/-! Two clusters of represented midpoints under the odd-target test. -/
@[expose] public section
namespace SquareFold.Swing.CloseWindows
variable {x y : ℕ → ℕ}
set_option maxHeartbeats 8500000
set_option Elab.async false

private theorem gap17_4_4 (p : CloseWindows x y 17 12) (total : x 0 + 31 ≤ x 17)
    (start : x 3 = x 0) (second : x 7 = x 4) : False := by
  have := (p.two 3 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 7 (by decide)
  have := p.interleave 4 (by decide)
  have := p.interleave 3 (by decide)
  have := p.one 2 (by decide)
  have := p.next 2 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap17_4_5 (p : CloseWindows x y 17 12) (total : x 0 + 31 ≤ x 17)
    (start : x 3 = x 0) (second : x 8 = x 5) : False := by
  have := (p.two 8 5 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 2 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 2 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 2 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 17 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 7 (by decide)
  have := p.next 7 (by decide)
  have := p.interleave 5 (by decide)
  have := p.interleave 3 (by decide)
  have := p.next 2 (by decide)
  have := p.interleave 2 (by decide)
  have := p.next 1 (by decide)
  have := p.interleave 1 (by decide)
  have := p.one 0 (by decide)
  have := p.next 0 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap17_4_6 (p : CloseWindows x y 17 12) (total : x 0 + 31 ≤ x 17)
    (start : x 3 = x 0) (second : x 9 = x 6) : False := by
  have := (p.two 9 5 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 5 2 11 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 5 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 3 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 16 (by decide)
  have := p.interleave 15 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 6 (by decide)
  have := p.interleave 3 (by decide)
  have := p.next 2 (by decide)
  have := p.interleave 2 (by decide)
  have := p.one 1 (by decide)
  have := p.next 1 (by decide)
  have := p.interleave 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap17_4_7 (p : CloseWindows x y 17 12) (total : x 0 + 31 ≤ x 17)
    (start : x 3 = x 0) (second : x 10 = x 7) : False := by
  have := (p.two 10 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 3 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.next 14 (by decide)
  have := p.one 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 10 (by decide)
  have := p.interleave 10 (by decide)
  have := p.next 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.interleave 7 (by decide)
  have := p.interleave 6 (by decide)
  have := p.interleave 3 (by decide)
  have := p.one 2 (by decide)
  have := p.next 2 (by decide)
  have := p.interleave 2 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap17_4_8 (p : CloseWindows x y 17 12) (total : x 0 + 31 ≤ x 17)
    (start : x 3 = x 0) (second : x 11 = x 8) : False := by
  have := (p.two 11 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 5 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 5 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 17 (by decide)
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
  have := p.interleave 8 (by decide)
  have := p.one 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap17_4_9 (p : CloseWindows x y 17 12) (total : x 0 + 31 ≤ x 17)
    (start : x 3 = x 0) (second : x 12 = x 9) : False := by
  have := (p.two 3 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 0 5 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 17 (by decide)
  have := p.one 12 (by decide)
  have := p.next 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.one 4 (by decide)
  have := p.interleave 4 (by decide)
  have := p.one 3 (by decide)
  have := p.interleave 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap17_4_10 (p : CloseWindows x y 17 12) (total : x 0 + 31 ≤ x 17)
    (start : x 3 = x 0) (second : x 13 = x 10) : False := by
  have := (p.two 8 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 1 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 17 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.next 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.interleave 10 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 5 (by decide)
  have := p.one 3 (by decide)
  have := p.next 2 (by decide)
  have := p.interleave 2 (by decide)
  have := p.next 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap17_4_11 (p : CloseWindows x y 17 12) (total : x 0 + 31 ≤ x 17)
    (start : x 3 = x 0) (second : x 14 = x 11) : False := by
  have := (p.two 8 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 5 3 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 3 9 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 17 (by decide)
  have := p.interleave 14 (by decide)
  have := p.next 13 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.next 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.interleave 11 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 6 (by decide)
  have := p.interleave 5 (by decide)
  have := p.interleave 4 (by decide)
  have := p.one 3 (by decide)
  have := p.interleave 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap17_4_12 (p : CloseWindows x y 17 12) (total : x 0 + 31 ≤ x 17)
    (start : x 3 = x 0) (second : x 15 = x 12) : False := by
  have := (p.two 8 4 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 4 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 5 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 3 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 17 (by decide)
  have := p.interleave 15 (by decide)
  have := p.one 12 (by decide)
  have := p.next 12 (by decide)
  have := p.interleave 12 (by decide)
  have := p.one 8 (by decide)
  have := p.interleave 8 (by decide)
  have := p.interleave 7 (by decide)
  have := p.one 3 (by decide)
  have := p.interleave 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

private theorem gap17_4_13 (p : CloseWindows x y 17 12) (total : x 0 + 31 ≤ x 17)
    (start : x 3 = x 0) (second : x 16 = x 13) : False := by
  have := (p.two 8 5 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 5 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.interleave 17 (by decide)
  have := p.interleave 16 (by decide)
  have := p.next 15 (by decide)
  have := p.interleave 15 (by decide)
  have := p.interleave 13 (by decide)
  have := p.one 12 (by decide)
  have := p.one 8 (by decide)
  have := p.interleave 8 (by decide)
  have := p.one 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind only

theorem gap17_4 {i : ℕ} (p : CloseWindows x y 17 12) (total : x 0 + 31 ≤ x 17)
    (start : x 3 = x 0) (lo : 4 ≤ i) (hi : i ≤ 13)
    (second : x (i+3) = x i) : False := by
  have : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gap17_4_4 p total start second
  · exact gap17_4_5 p total start second
  · exact gap17_4_6 p total start second
  · exact gap17_4_7 p total start second
  · exact gap17_4_8 p total start second
  · exact gap17_4_9 p total start second
  · exact gap17_4_10 p total start second
  · exact gap17_4_11 p total start second
  · exact gap17_4_12 p total start second
  · exact gap17_4_13 p total start second

end SquareFold.Swing.CloseWindows
