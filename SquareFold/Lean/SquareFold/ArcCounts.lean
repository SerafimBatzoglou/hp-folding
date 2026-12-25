module

public import Mathlib.Data.Nat.Basic

/-! A certificate for the center counts between 18 consecutive midpoints.
The two 5-token groups can be named in either order. With 6 and 4
tokens we allow every starting position of the second group. -/
@[expose] public section
namespace SquareFold.Swing

/-- Prefix counts from the first midpoint. A block of m slots
uses up m−1 midpoints. Discard at most two centers at its ends. -/
structure Stops (x : ℕ → ℕ) : Prop where
  mono : ∀ i j, i ≤ j → j ≤ 18 → x i ≤ x j
  total : x 0 + 34 ≤ x 18
  one : ∀ i, i ≤ 13 → x (i+5) ≤ x i + 15
  two : ∀ i m l t, 1 ≤ m → m ≤ 5 → 1 ≤ l → i+l ≤ 13 → t = l ∨ t+l = 14 →
    x (i+m) ≤ x i + (t+1) ∨ x (i+5+l) ≤ x (i+m+l-1) + (15-t)

namespace Stops
variable {x : ℕ → ℕ} (p : Stops x)
include p
set_option maxHeartbeats 4000000

private theorem stop5_0 (a : x 4 = x 0) (b : x 9 = x 5) : False := by
  have := p.total
  have := p.one 0 (by decide)
  have := p.one 9 (by decide)
  have := p.one 11 (by decide)
  have := p.one 13 (by decide)
  have := p.two 4 1 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 1 9 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 9 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 9 4 4 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 4 (by decide) (by decide)
  have := p.mono 4 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 9 (by decide) (by decide)
  have := p.mono 9 11 (by decide) (by decide)
  have := p.mono 11 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 16 (by decide) (by decide)
  have := p.mono 16 18 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

private theorem stop5_1 (a : x 4 = x 0) (b : x 10 = x 6) : False := by
  have := p.total
  have := p.one 4 (by decide)
  have := p.one 10 (by decide)
  have := p.one 13 (by decide)
  have := p.two 4 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 2 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 2 9 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 4 (by decide) (by decide)
  have := p.mono 4 6 (by decide) (by decide)
  have := p.mono 6 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 18 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

private theorem stop5_2 (a : x 4 = x 0) (b : x 11 = x 7) : False := by
  have := p.total
  have := p.one 3 (by decide)
  have := p.one 11 (by decide)
  have := p.one 13 (by decide)
  have := p.two 3 4 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 1 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 3 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 3 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 3 9 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 3 (by decide) (by decide)
  have := p.mono 3 4 (by decide) (by decide)
  have := p.mono 4 5 (by decide) (by decide)
  have := p.mono 5 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 18 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

private theorem stop5_3 (a : x 4 = x 0) (b : x 12 = x 8) : False := by
  have := p.total
  have := p.one 4 (by decide)
  have := p.one 8 (by decide)
  have := p.one 13 (by decide)
  have := p.two 4 2 9 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 4 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 4 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 4 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 2 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 1 1 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 4 (by decide) (by decide)
  have := p.mono 4 6 (by decide) (by decide)
  have := p.mono 6 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 18 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

private theorem stop5_4 (a : x 4 = x 0) (b : x 13 = x 9) : False := by
  have := p.total
  have := p.one 4 (by decide)
  have := p.one 13 (by decide)
  have := p.mono 0 4 (by decide) (by decide)
  have := p.mono 4 9 (by decide) (by decide)
  have := p.mono 9 13 (by decide) (by decide)
  have := p.mono 13 18 (by decide) (by decide)
  simp only [Nat.reduceAdd] at *
  omega

private theorem stop6_0 (a : x 5 = x 0) (b : x 9 = x 6) : False := by
  have := p.total
  have := p.one 5 (by decide)
  have := p.one 8 (by decide)
  have := p.one 13 (by decide)
  have := p.two 5 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 4 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 8 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 9 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 12 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 18 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

private theorem stop6_1 (a : x 5 = x 0) (b : x 10 = x 7) : False := by
  have := p.total
  have := p.one 5 (by decide)
  have := p.one 10 (by decide)
  have := p.one 13 (by decide)
  have := p.two 5 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 2 4 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 2 8 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 7 (by decide) (by decide)
  have := p.mono 7 10 (by decide) (by decide)
  have := p.mono 10 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 18 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

private theorem stop6_2 (a : x 5 = x 0) (b : x 11 = x 8) : False := by
  have := p.total
  have := p.one 3 (by decide)
  have := p.one 11 (by decide)
  have := p.one 13 (by decide)
  have := p.two 5 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 4 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 3 (by decide) (by decide)
  have := p.mono 3 5 (by decide) (by decide)
  have := p.mono 5 8 (by decide) (by decide)
  have := p.mono 8 11 (by decide) (by decide)
  have := p.mono 11 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 18 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

private theorem stop6_3 (a : x 5 = x 0) (b : x 12 = x 9) : False := by
  have := p.total
  have := p.one 5 (by decide)
  have := p.one 11 (by decide)
  have := p.one 13 (by decide)
  have := p.two 5 4 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 4 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 11 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 16 (by decide) (by decide)
  have := p.mono 16 18 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

private theorem stop6_4 (a : x 5 = x 0) (b : x 13 = x 10) : False := by
  have := p.total
  have := p.one 5 (by decide)
  have := p.one 13 (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 10 (by decide) (by decide)
  have := p.mono 10 13 (by decide) (by decide)
  have := p.mono 13 18 (by decide) (by decide)
  simp only [Nat.reduceAdd] at *
  omega

private theorem stop6_5 (a : x 5 = x 0) (b : x 14 = x 11) : False := by
  have := p.total
  have := p.one 5 (by decide)
  have := p.one 6 (by decide)
  have := p.one 13 (by decide)
  have := p.two 5 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 1 8 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 9 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 16 (by decide) (by decide)
  have := p.mono 16 18 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

private theorem stop6_6 (a : x 5 = x 0) (b : x 15 = x 12) : False := by
  have := p.total
  have := p.one 5 (by decide)
  have := p.one 7 (by decide)
  have := p.one 13 (by decide)
  have := p.two 5 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 2 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 9 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 15 (by decide) (by decide)
  have := p.mono 15 18 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

private theorem stop6_7 (a : x 5 = x 0) (b : x 16 = x 13) : False := by
  have := p.total
  have := p.one 5 (by decide)
  have := p.one 8 (by decide)
  have := p.one 13 (by decide)
  have := p.two 5 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 9 4 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 9 4 4 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 13 (by decide) (by decide)
  have := p.mono 13 16 (by decide) (by decide)
  have := p.mono 16 18 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

private theorem stop6_8 (a : x 5 = x 0) (b : x 17 = x 14) : False := by
  have := p.total
  have := p.one 5 (by decide)
  have := p.one 7 (by decide)
  have := p.one 9 (by decide)
  have := p.one 13 (by decide)
  have := p.two 5 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 4 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 8 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 9 4 4 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 7 (by decide) (by decide)
  have := p.mono 7 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 16 (by decide) (by decide)
  have := p.mono 16 17 (by decide) (by decide)
  have := p.mono 17 18 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

theorem five {i : ℕ} (a : x 4 = x 0) (lo : 5 ≤ i) (hi : i ≤ 9)
    (b : x (i+4) = x i) : False := by
  have : i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact p.stop5_0 a b
  · exact p.stop5_1 a b
  · exact p.stop5_2 a b
  · exact p.stop5_3 a b
  · exact p.stop5_4 a b

theorem six {i : ℕ} (a : x 5 = x 0) (lo : 6 ≤ i) (hi : i ≤ 14)
    (b : x (i+3) = x i) : False := by
  have : i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p.stop6_0 a b
  · exact p.stop6_1 a b
  · exact p.stop6_2 a b
  · exact p.stop6_3 a b
  · exact p.stop6_4 a b
  · exact p.stop6_5 a b
  · exact p.stop6_6 a b
  · exact p.stop6_7 a b
  · exact p.stop6_8 a b

end Stops
end SquareFold.Swing
