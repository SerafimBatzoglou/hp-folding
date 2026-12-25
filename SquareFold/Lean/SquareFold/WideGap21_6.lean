module

public import SquareFold.ArcPeak

/-! Two empty groups of slots between represented midpoints. -/
@[expose] public section
namespace SquareFold.Swing.Windows
variable {x : ℕ → ℕ}
set_option maxHeartbeats 6000000
set_option Elab.async false

private theorem gap21_6_6 (p : Windows x 21 15) (total : x 0 + 38 ≤ x 21)
    (start : x 5 = x 0) (second : x 10 = x 6) : False := by
  have := p.one 5 (by decide)
  have := p.one 15 (by decide)
  have := p.one 10 (by decide)
  have := p.two 5 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 6 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 5 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 5 2 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 18 (by decide) (by decide)
  have := p.mono 18 19 (by decide) (by decide)
  have := p.mono 19 21 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap21_6_7 (p : Windows x 21 15) (total : x 0 + 38 ≤ x 21)
    (start : x 5 = x 0) (second : x 11 = x 7) : False := by
  have := p.one 3 (by decide)
  have := p.one 15 (by decide)
  have := p.one 12 (by decide)
  have := p.one 10 (by decide)
  have := p.two 5 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 2 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 2 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 4 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 3 (by decide) (by decide)
  have := p.mono 3 5 (by decide) (by decide)
  have := p.mono 5 7 (by decide) (by decide)
  have := p.mono 7 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 18 (by decide) (by decide)
  have := p.mono 18 21 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap21_6_8 (p : Windows x 21 15) (total : x 0 + 38 ≤ x 21)
    (start : x 5 = x 0) (second : x 12 = x 8) : False := by
  have := p.one 2 (by decide)
  have := p.one 15 (by decide)
  have := p.one 11 (by decide)
  have := p.two 5 3 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 2 (by decide) (by decide)
  have := p.mono 2 5 (by decide) (by decide)
  have := p.mono 5 8 (by decide) (by decide)
  have := p.mono 8 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 17 (by decide) (by decide)
  have := p.mono 17 21 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap21_6_9 (p : Windows x 21 15) (total : x 0 + 38 ≤ x 21)
    (start : x 5 = x 0) (second : x 13 = x 9) : False := by
  have := p.one 3 (by decide)
  have := p.one 15 (by decide)
  have := p.one 13 (by decide)
  have := p.two 5 5 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 5 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 6 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 6 2 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 3 (by decide) (by decide)
  have := p.mono 3 5 (by decide) (by decide)
  have := p.mono 5 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 15 (by decide) (by decide)
  have := p.mono 15 18 (by decide) (by decide)
  have := p.mono 18 19 (by decide) (by decide)
  have := p.mono 19 20 (by decide) (by decide)
  have := p.mono 20 21 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap21_6_10 (p : Windows x 21 15) (total : x 0 + 38 ≤ x 21)
    (start : x 5 = x 0) (second : x 14 = x 10) : False := by
  have := p.one 4 (by decide)
  have := p.one 15 (by decide)
  have := p.one 14 (by decide)
  have := p.two 9 6 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 9 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 8 3 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 6 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 5 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 14 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 13 6 2 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 4 (by decide) (by decide)
  have := p.mono 4 5 (by decide) (by decide)
  have := p.mono 5 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 17 (by decide) (by decide)
  have := p.mono 17 18 (by decide) (by decide)
  have := p.mono 18 19 (by decide) (by decide)
  have := p.mono 19 20 (by decide) (by decide)
  have := p.mono 20 21 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap21_6_11 (p : Windows x 21 15) (total : x 0 + 38 ≤ x 21)
    (start : x 5 = x 0) (second : x 15 = x 11) : False := by
  have := p.one 5 (by decide)
  have := p.one 15 (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 11 (by decide) (by decide)
  have := p.mono 11 15 (by decide) (by decide)
  have := p.mono 15 21 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap21_6_12 (p : Windows x 21 15) (total : x 0 + 38 ≤ x 21)
    (start : x 5 = x 0) (second : x 16 = x 12) : False := by
  have := p.one 6 (by decide)
  have := p.one 5 (by decide)
  have := p.one 15 (by decide)
  have := p.two 8 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 7 5 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 6 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 6 1 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 2 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 2 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 17 (by decide) (by decide)
  have := p.mono 17 18 (by decide) (by decide)
  have := p.mono 18 20 (by decide) (by decide)
  have := p.mono 20 21 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap21_6_13 (p : Windows x 21 15) (total : x 0 + 38 ≤ x 21)
    (start : x 5 = x 0) (second : x 17 = x 13) : False := by
  have := p.one 7 (by decide)
  have := p.one 5 (by decide)
  have := p.one 15 (by decide)
  have := p.two 8 3 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 5 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 3 (by decide) (by decide)
  have := p.mono 3 5 (by decide) (by decide)
  have := p.mono 5 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 11 (by decide) (by decide)
  have := p.mono 11 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 17 (by decide) (by decide)
  have := p.mono 17 21 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap21_6_14 (p : Windows x 21 15) (total : x 0 + 38 ≤ x 21)
    (start : x 5 = x 0) (second : x 18 = x 14) : False := by
  have := p.one 8 (by decide)
  have := p.one 4 (by decide)
  have := p.one 15 (by decide)
  have := p.two 9 4 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 4 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 4 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 4 (by decide) (by decide)
  have := p.mono 4 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 18 (by decide) (by decide)
  have := p.mono 18 21 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap21_6_15 (p : Windows x 21 15) (total : x 0 + 38 ≤ x 21)
    (start : x 5 = x 0) (second : x 19 = x 15) : False := by
  have := p.one 9 (by decide)
  have := p.one 5 (by decide)
  have := p.one 15 (by decide)
  have := p.two 7 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 5 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 5 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 5 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 19 (by decide) (by decide)
  have := p.mono 19 21 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap21_6_16 (p : Windows x 21 15) (total : x 0 + 38 ≤ x 21)
    (start : x 5 = x 0) (second : x 20 = x 16) : False := by
  have := p.one 5 (by decide)
  have := p.one 15 (by decide)
  have := p.one 10 (by decide)
  have := p.two 5 6 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 6 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 5 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 5 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 5 2 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 5 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 19 (by decide) (by decide)
  have := p.mono 19 20 (by decide) (by decide)
  have := p.mono 20 21 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem gap21_6 {i : ℕ} (p : Windows x 21 15) (total : x 0 + 38 ≤ x 21)
    (start : x 5 = x 0) (lo : 6 ≤ i) (hi : i ≤ 16)
    (second : x (i+4) = x i) : False := by
  have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gap21_6_6 p total start second
  · exact gap21_6_7 p total start second
  · exact gap21_6_8 p total start second
  · exact gap21_6_9 p total start second
  · exact gap21_6_10 p total start second
  · exact gap21_6_11 p total start second
  · exact gap21_6_12 p total start second
  · exact gap21_6_13 p total start second
  · exact gap21_6_14 p total start second
  · exact gap21_6_15 p total start second
  · exact gap21_6_16 p total start second

end SquareFold.Swing.Windows
