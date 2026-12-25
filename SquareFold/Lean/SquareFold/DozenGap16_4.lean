module

public import SquareFold.Guarded

/-! Center and occupied slot exclusions at twelve matches. -/
@[expose] public section
namespace SquareFold.Swing
variable {x : ℕ → ℕ}
set_option maxHeartbeats 7000000
set_option Elab.async false

private theorem dozen16_4_4 (p : Windows x 16 11) (total : x 0 + 29 ≤ x 16)
    (start : x 3 = x 0) (second : x 7 = x 4) : False := by
  have := p.two 7 4 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 7 4 2 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 1 8 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 1 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 11 (by decide)
  have := p.one 7 (by decide)
  have := p.one 2 (by decide)
  have := p.mono 0 2 (by decide) (by decide)
  have := p.mono 2 3 (by decide) (by decide)
  have := p.mono 3 4 (by decide) (by decide)
  have := p.mono 4 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 14 (by decide) (by decide)
  have := p.mono 14 16 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem dozen16_4_5 (p : Windows x 16 11) (total : x 0 + 29 ≤ x 16)
    (start : x 3 = x 0) (second : x 8 = x 5) : False := by
  have := p.two 8 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 2 8 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 2 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 11 (by decide)
  have := p.one 8 (by decide)
  have := p.one 0 (by decide)
  have := p.mono 0 3 (by decide) (by decide)
  have := p.mono 3 5 (by decide) (by decide)
  have := p.mono 5 8 (by decide) (by decide)
  have := p.mono 8 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 16 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem dozen16_4_6 (p : Windows x 16 11) (total : x 0 + 29 ≤ x 16)
    (start : x 3 = x 0) (second : x 9 = x 6) : False := by
  have := p.two 9 3 2 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 9 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 8 5 3 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 3 8 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 3 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 3 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 11 (by decide)
  have := p.one 8 (by decide)
  have := p.one 1 (by decide)
  have := p.mono 0 1 (by decide) (by decide)
  have := p.mono 1 3 (by decide) (by decide)
  have := p.mono 3 6 (by decide) (by decide)
  have := p.mono 6 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem dozen16_4_7 (p : Windows x 16 11) (total : x 0 + 29 ≤ x 16)
    (start : x 3 = x 0) (second : x 10 = x 7) : False := by
  have := p.two 10 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 5 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 3 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 5 3 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 4 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 2 2 9 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 1 5 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 11 (by decide)
  have := p.one 10 (by decide)
  have := p.one 2 (by decide)
  have := p.mono 0 1 (by decide) (by decide)
  have := p.mono 1 2 (by decide) (by decide)
  have := p.mono 2 3 (by decide) (by decide)
  have := p.mono 3 4 (by decide) (by decide)
  have := p.mono 4 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem dozen16_4_8 (p : Windows x 16 11) (total : x 0 + 29 ≤ x 16)
    (start : x 3 = x 0) (second : x 11 = x 8) : False := by
  have := p.one 11 (by decide)
  have := p.one 3 (by decide)
  have := p.mono 0 3 (by decide) (by decide)
  have := p.mono 3 8 (by decide) (by decide)
  have := p.mono 8 11 (by decide) (by decide)
  have := p.mono 11 16 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem dozen16_4_9 (p : Windows x 16 11) (total : x 0 + 29 ≤ x 16)
    (start : x 3 = x 0) (second : x 12 = x 9) : False := by
  have := p.two 7 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 3 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 3 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 3 7 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 1 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 2 5 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 2 4 2 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 2 2 9 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 11 (by decide)
  have := p.one 4 (by decide)
  have := p.one 3 (by decide)
  have := p.mono 0 2 (by decide) (by decide)
  have := p.mono 2 3 (by decide) (by decide)
  have := p.mono 3 4 (by decide) (by decide)
  have := p.mono 4 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem dozen16_4_10 (p : Windows x 16 11) (total : x 0 + 29 ≤ x 16)
    (start : x 3 = x 0) (second : x 13 = x 10) : False := by
  have := p.two 8 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 7 3 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 3 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 3 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 5 1 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 3 8 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 2 5 3 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 11 (by decide)
  have := p.one 5 (by decide)
  have := p.one 3 (by decide)
  have := p.mono 0 2 (by decide) (by decide)
  have := p.mono 2 3 (by decide) (by decide)
  have := p.mono 3 4 (by decide) (by decide)
  have := p.mono 4 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 13 (by decide) (by decide)
  have := p.mono 13 16 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem dozen16_4_11 (p : Windows x 16 11) (total : x 0 + 29 ≤ x 16)
    (start : x 3 = x 0) (second : x 14 = x 11) : False := by
  have := p.two 7 4 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 4 8 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 11 (by decide)
  have := p.one 6 (by decide)
  have := p.one 3 (by decide)
  have := p.mono 0 3 (by decide) (by decide)
  have := p.mono 3 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 11 (by decide) (by decide)
  have := p.mono 11 14 (by decide) (by decide)
  have := p.mono 14 16 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

private theorem dozen16_4_12 (p : Windows x 16 11) (total : x 0 + 29 ≤ x 16)
    (start : x 3 = x 0) (second : x 15 = x 12) : False := by
  have := p.two 7 5 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 5 8 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 4 2 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 2 5 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 2 4 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 11 (by decide)
  have := p.one 7 (by decide)
  have := p.one 3 (by decide)
  have := p.mono 0 2 (by decide) (by decide)
  have := p.mono 2 3 (by decide) (by decide)
  have := p.mono 3 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem Windows.dozen16_4 {i : ℕ} (p : Windows x 16 11) (total : x 0 + 29 ≤ x 16)
    (start : x 3 = x 0) (lo : 4 ≤ i) (hi : i ≤ 12)
    (second : x (i+3) = x i) : False := by
  have : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dozen16_4_4 p total start second
  · exact dozen16_4_5 p total start second
  · exact dozen16_4_6 p total start second
  · exact dozen16_4_7 p total start second
  · exact dozen16_4_8 p total start second
  · exact dozen16_4_9 p total start second
  · exact dozen16_4_10 p total start second
  · exact dozen16_4_11 p total start second
  · exact dozen16_4_12 p total start second

end SquareFold.Swing
