module

public import SquareFold.ArcPeak

/-! Two empty groups of slots between represented midpoints. -/
@[expose] public section
namespace SquareFold.Swing.Windows
variable {x : ℕ → ℕ}
set_option maxHeartbeats 6000000
set_option Elab.async false

private theorem gap22_6_6 (p : Windows x 22 15) (total : x 0 + 39 ≤ x 22)
    (start : x 5 = x 0) (second : x 10 = x 6) : False := by
  have := p.one 8 (by decide)
  have := p.one 15 (by decide)
  have := p.one 0 (by decide)
  have := p.two 5 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap22_6_7 (p : Windows x 22 15) (total : x 0 + 39 ≤ x 22)
    (start : x 5 = x 0) (second : x 11 = x 7) : False := by
  have := p.one 5 (by decide)
  have := p.one 15 (by decide)
  have := p.one 10 (by decide)
  have := p.two 5 5 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 4 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 3 (by decide) (by decide)
  have := p.mono 3 5 (by decide) (by decide)
  have := p.mono 5 7 (by decide) (by decide)
  have := p.mono 7 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 15 (by decide) (by decide)
  have := p.mono 15 17 (by decide) (by decide)
  have := p.mono 17 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap22_6_8 (p : Windows x 22 15) (total : x 0 + 39 ≤ x 22)
    (start : x 5 = x 0) (second : x 12 = x 8) : False := by
  have := p.one 15 (by decide)
  have := p.one 12 (by decide)
  have := p.one 1 (by decide)
  have := p.two 5 3 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 5 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 1 (by decide) (by decide)
  have := p.mono 1 5 (by decide) (by decide)
  have := p.mono 5 8 (by decide) (by decide)
  have := p.mono 8 12 (by decide) (by decide)
  have := p.mono 12 15 (by decide) (by decide)
  have := p.mono 15 17 (by decide) (by decide)
  have := p.mono 17 19 (by decide) (by decide)
  have := p.mono 19 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap22_6_9 (p : Windows x 22 15) (total : x 0 + 39 ≤ x 22)
    (start : x 5 = x 0) (second : x 13 = x 9) : False := by
  have := p.one 2 (by decide)
  have := p.one 15 (by decide)
  have := p.one 12 (by decide)
  have := p.two 5 6 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 6 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 2 (by decide) (by decide)
  have := p.mono 2 3 (by decide) (by decide)
  have := p.mono 3 5 (by decide) (by decide)
  have := p.mono 5 9 (by decide) (by decide)
  have := p.mono 9 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 15 (by decide) (by decide)
  have := p.mono 15 17 (by decide) (by decide)
  have := p.mono 17 19 (by decide) (by decide)
  have := p.mono 19 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap22_6_10 (p : Windows x 22 15) (total : x 0 + 39 ≤ x 22)
    (start : x 5 = x 0) (second : x 14 = x 10) : False := by
  have := p.one 3 (by decide)
  have := p.one 15 (by decide)
  have := p.one 14 (by decide)
  have := p.two 8 7 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 7 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 7 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 3 (by decide) (by decide)
  have := p.mono 3 5 (by decide) (by decide)
  have := p.mono 5 8 (by decide) (by decide)
  have := p.mono 8 10 (by decide) (by decide)
  have := p.mono 10 12 (by decide) (by decide)
  have := p.mono 12 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 21 (by decide) (by decide)
  have := p.mono 21 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap22_6_11 (p : Windows x 22 15) (total : x 0 + 39 ≤ x 22)
    (start : x 5 = x 0) (second : x 15 = x 11) : False := by
  have := p.one 4 (by decide)
  have := p.one 15 (by decide)
  have := p.mono 0 4 (by decide) (by decide)
  have := p.mono 4 5 (by decide) (by decide)
  have := p.mono 5 11 (by decide) (by decide)
  have := p.mono 11 15 (by decide) (by decide)
  have := p.mono 15 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap22_6_12 (p : Windows x 22 15) (total : x 0 + 39 ≤ x 22)
    (start : x 5 = x 0) (second : x 16 = x 12) : False := by
  have := p.one 5 (by decide)
  have := p.one 15 (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 12 (by decide) (by decide)
  have := p.mono 12 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap22_6_13 (p : Windows x 22 15) (total : x 0 + 39 ≤ x 22)
    (start : x 5 = x 0) (second : x 17 = x 13) : False := by
  have := p.one 6 (by decide)
  have := p.one 5 (by decide)
  have := p.one 15 (by decide)
  have := p.two 5 3 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 0 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 8 (by decide) (by decide)
  have := p.mono 8 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 17 (by decide) (by decide)
  have := p.mono 17 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap22_6_14 (p : Windows x 22 15) (total : x 0 + 39 ≤ x 22)
    (start : x 5 = x 0) (second : x 18 = x 14) : False := by
  have := p.one 7 (by decide)
  have := p.one 5 (by decide)
  have := p.one 15 (by decide)
  have := p.two 5 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 2 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 4 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 4 11 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 4 (by decide) (by decide)
  have := p.mono 4 5 (by decide) (by decide)
  have := p.mono 5 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 12 (by decide) (by decide)
  have := p.mono 12 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 18 (by decide) (by decide)
  have := p.mono 18 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap22_6_15 (p : Windows x 22 15) (total : x 0 + 39 ≤ x 22)
    (start : x 5 = x 0) (second : x 19 = x 15) : False := by
  have := p.one 5 (by decide)
  have := p.one 15 (by decide)
  have := p.one 11 (by decide)
  have := p.two 5 5 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 5 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 5 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 5 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 15 (by decide) (by decide)
  have := p.mono 15 17 (by decide) (by decide)
  have := p.mono 17 18 (by decide) (by decide)
  have := p.mono 18 19 (by decide) (by decide)
  have := p.mono 19 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap22_6_16 (p : Windows x 22 15) (total : x 0 + 39 ≤ x 22)
    (start : x 5 = x 0) (second : x 20 = x 16) : False := by
  have := p.one 9 (by decide)
  have := p.one 5 (by decide)
  have := p.one 15 (by decide)
  have := p.two 6 5 9 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 5 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 5 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 5 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 6 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 5 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 17 (by decide) (by decide)
  have := p.mono 17 19 (by decide) (by decide)
  have := p.mono 19 20 (by decide) (by decide)
  have := p.mono 20 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem gap22_6_17 (p : Windows x 22 15) (total : x 0 + 39 ≤ x 22)
    (start : x 5 = x 0) (second : x 21 = x 17) : False := by
  have := p.one 8 (by decide)
  have := p.one 5 (by decide)
  have := p.one 15 (by decide)
  have := p.one 10 (by decide)
  have := p.two 5 7 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 7 12 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 7 3 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 3 (by decide) (by decide)
  have := p.mono 3 5 (by decide) (by decide)
  have := p.mono 5 8 (by decide) (by decide)
  have := p.mono 8 10 (by decide) (by decide)
  have := p.mono 10 12 (by decide) (by decide)
  have := p.mono 12 15 (by decide) (by decide)
  have := p.mono 15 17 (by decide) (by decide)
  have := p.mono 17 19 (by decide) (by decide)
  have := p.mono 19 21 (by decide) (by decide)
  have := p.mono 21 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem gap22_6 {i : ℕ} (p : Windows x 22 15) (total : x 0 + 39 ≤ x 22)
    (start : x 5 = x 0) (lo : 6 ≤ i) (hi : i ≤ 17)
    (second : x (i+4) = x i) : False := by
  have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gap22_6_6 p total start second
  · exact gap22_6_7 p total start second
  · exact gap22_6_8 p total start second
  · exact gap22_6_9 p total start second
  · exact gap22_6_10 p total start second
  · exact gap22_6_11 p total start second
  · exact gap22_6_12 p total start second
  · exact gap22_6_13 p total start second
  · exact gap22_6_14 p total start second
  · exact gap22_6_15 p total start second
  · exact gap22_6_16 p total start second
  · exact gap22_6_17 p total start second

end SquareFold.Swing.Windows
