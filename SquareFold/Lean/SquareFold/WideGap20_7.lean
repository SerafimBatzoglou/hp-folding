module

public import SquareFold.ArcPeak

/-! Two empty groups of slots between represented midpoints. -/
@[expose] public section
namespace SquareFold.Swing.Windows
variable {x : ℕ → ℕ}
set_option maxHeartbeats 6000000
set_option Elab.async false

private theorem gap20_7_7 (p : Windows x 20 15) (total : x 0 + 39 ≤ x 20)
    (start : x 6 = x 0) (second : x 10 = x 7) : False := by
  have := p.one 6 (by decide)
  have := p.one 15 (by decide)
  have := p.one 10 (by decide)
  have := p.two 6 1 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 1 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 14 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 20 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap20_7_8 (p : Windows x 20 15) (total : x 0 + 39 ≤ x 20)
    (start : x 6 = x 0) (second : x 11 = x 8) : False := by
  have := p.one 3 (by decide)
  have := p.one 15 (by decide)
  have := p.one 13 (by decide)
  have := p.one 11 (by decide)
  have := p.two 7 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 2 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 2 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 2 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 1 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 5 12 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 5 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 5 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 3 (by decide) (by decide)
  have := p.mono 3 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 13 (by decide) (by decide)
  have := p.mono 13 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 18 (by decide) (by decide)
  have := p.mono 18 19 (by decide) (by decide)
  have := p.mono 19 20 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap20_7_9 (p : Windows x 20 15) (total : x 0 + 39 ≤ x 20)
    (start : x 6 = x 0) (second : x 12 = x 9) : False := by
  have := p.one 4 (by decide)
  have := p.one 15 (by decide)
  have := p.one 12 (by decide)
  have := p.two 8 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 7 2 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 3 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 2 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 3 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 4 (by decide) (by decide)
  have := p.mono 4 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 12 (by decide) (by decide)
  have := p.mono 12 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 17 (by decide) (by decide)
  have := p.mono 17 20 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap20_7_10 (p : Windows x 20 15) (total : x 0 + 39 ≤ x 20)
    (start : x 6 = x 0) (second : x 13 = x 10) : False := by
  have := p.one 5 (by decide)
  have := p.one 15 (by decide)
  have := p.one 13 (by decide)
  have := p.two 9 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 4 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 4 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 13 4 2 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 15 (by decide) (by decide)
  have := p.mono 15 17 (by decide) (by decide)
  have := p.mono 17 18 (by decide) (by decide)
  have := p.mono 18 20 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap20_7_11 (p : Windows x 20 15) (total : x 0 + 39 ≤ x 20)
    (start : x 6 = x 0) (second : x 14 = x 11) : False := by
  have := p.one 6 (by decide)
  have := p.one 15 (by decide)
  have := p.one 14 (by decide)
  have := p.two 6 5 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 5 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 14 5 1 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 14 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 5 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 6 (by decide) (by decide)
  have := p.mono 6 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 19 (by decide) (by decide)
  have := p.mono 19 20 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap20_7_12 (p : Windows x 20 15) (total : x 0 + 39 ≤ x 20)
    (start : x 6 = x 0) (second : x 15 = x 12) : False := by
  have := p.one 7 (by decide)
  have := p.one 6 (by decide)
  have := p.one 15 (by decide)
  have := p.two 6 5 1 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 1 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 1 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 1 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 15 (by decide) (by decide)
  have := p.mono 15 20 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap20_7_13 (p : Windows x 20 15) (total : x 0 + 39 ≤ x 20)
    (start : x 6 = x 0) (second : x 16 = x 13) : False := by
  have := p.one 8 (by decide)
  have := p.one 6 (by decide)
  have := p.one 15 (by decide)
  have := p.two 9 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 8 5 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 3 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 2 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 2 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 2 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 2 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 6 (by decide) (by decide)
  have := p.mono 6 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 17 (by decide) (by decide)
  have := p.mono 17 20 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap20_7_14 (p : Windows x 20 15) (total : x 0 + 39 ≤ x 20)
    (start : x 6 = x 0) (second : x 17 = x 14) : False := by
  have := p.one 9 (by decide)
  have := p.one 6 (by decide)
  have := p.one 15 (by decide)
  have := p.two 9 3 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 3 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 3 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 3 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 6 (by decide) (by decide)
  have := p.mono 6 9 (by decide) (by decide)
  have := p.mono 9 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 17 (by decide) (by decide)
  have := p.mono 17 20 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap20_7_15 (p : Windows x 20 15) (total : x 0 + 39 ≤ x 20)
    (start : x 6 = x 0) (second : x 18 = x 15) : False := by
  have := p.one 9 (by decide)
  have := p.one 6 (by decide)
  have := p.one 15 (by decide)
  have := p.one 10 (by decide)
  have := p.two 7 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 5 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 4 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 4 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 5 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 5 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 18 (by decide) (by decide)
  have := p.mono 18 19 (by decide) (by decide)
  have := p.mono 19 20 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap20_7_16 (p : Windows x 20 15) (total : x 0 + 39 ≤ x 20)
    (start : x 6 = x 0) (second : x 19 = x 16) : False := by
  have := p.one 6 (by decide)
  have := p.one 15 (by decide)
  have := p.one 11 (by decide)
  have := p.two 6 5 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 5 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 5 1 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 5 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 5 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 6 (by decide) (by decide)
  have := p.mono 6 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 17 (by decide) (by decide)
  have := p.mono 17 19 (by decide) (by decide)
  have := p.mono 19 20 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem gap20_7 {i : ℕ} (p : Windows x 20 15) (total : x 0 + 39 ≤ x 20)
    (start : x 6 = x 0) (lo : 7 ≤ i) (hi : i ≤ 16)
    (second : x (i+3) = x i) : False := by
  have : i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gap20_7_7 p total start second
  · exact gap20_7_8 p total start second
  · exact gap20_7_9 p total start second
  · exact gap20_7_10 p total start second
  · exact gap20_7_11 p total start second
  · exact gap20_7_12 p total start second
  · exact gap20_7_13 p total start second
  · exact gap20_7_14 p total start second
  · exact gap20_7_15 p total start second
  · exact gap20_7_16 p total start second

end SquareFold.Swing.Windows
