module

public import SquareFold.CloseWheel

/-! Cyclic prefix inequalities for two large groups. -/
@[expose] public section
namespace SquareFold.Swing.Arcs.Wheel
variable {x y : ℕ → ℕ} {a : ℕ}
set_option maxHeartbeats 8500000
set_option Elab.async false

private theorem eight1 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 1 4) : False := by
  have := h1.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 6 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 5 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 15 (by decide)
  have := p.one 14 (by decide)
  have := (p.two 13 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 13 (by decide)
  have := (p.two 12 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 10 (by decide)
  have := p.adjacent 8 (by decide)
  have := p.adjacent 5 (by decide)
  have := (p.two 4 1 11 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 3 (by decide)
  have := p.adjacent 1 (by decide)
  have := (p.two 0 2 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 0 1 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.one 0 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 2 (by decide)
  have := p.period 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem eight2 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 2 4) : False := by
  have := h1.first
  have := h0.first
  have := p.one 15 (by decide)
  have := p.adjacent 15 (by decide)
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := (p.two 0 3 11 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 0 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 0 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 0 3 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 0 1 7 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem eight3 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 3 4) : False := by
  have := h1.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 5 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := (p.two 0 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 0 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.one 0 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem eight4 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 4 4) : False := by
  have := h1.mixed 12 1 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 8 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 5 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 13 (by decide)
  have := p.adjacent 11 (by decide)
  have := (p.two 3 2 7 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 0 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 0 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 0 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem eight5 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 5 4) : False := by
  have := h1.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 8 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 5 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 14 (by decide)
  have := p.adjacent 13 (by decide)
  have := p.adjacent 11 (by decide)
  have := p.adjacent 8 (by decide)
  have := p.adjacent 6 (by decide)
  have := (p.two 4 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := (p.two 0 4 10 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 0 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.period 0 (by decide)
  have := p.period 2 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem eight6 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 6 4) : False := by
  have := h1.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 8 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 6 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 5 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.one 13 (by decide)
  have := p.adjacent 13 (by decide)
  have := (p.two 12 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 10 (by decide)
  have := p.adjacent 8 (by decide)
  have := p.adjacent 7 (by decide)
  have := p.adjacent 6 (by decide)
  have := p.adjacent 5 (by decide)
  have := p.adjacent 4 (by decide)
  have := (p.two 0 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem eight7 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 7 4) : False := by
  have := h1.first
  have := h0.mixed 7 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 6 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.one 13 (by decide)
  have := p.adjacent 13 (by decide)
  have := (p.two 10 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 7 (by decide)
  have := p.adjacent 6 (by decide)
  have := (p.two 0 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem eight8 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 8 4) : False := by
  have := h1.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 8 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 5 8 (by decide) (by decide) (by decide) (by decide)
  have := p.adjacent 13 (by decide)
  have := p.adjacent 12 (by decide)
  have := (p.two 8 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 6 (by decide)
  have := p.adjacent 5 (by decide)
  have := (p.two 4 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 2 4 7 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 0 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 0 2 3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.one 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 5 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem eight9 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 9 4) : False := by
  have := h1.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 7 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 6 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 15 (by decide)
  have := (p.two 11 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 9 (by decide)
  have := p.adjacent 7 (by decide)
  have := (p.two 2 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 0 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.one 0 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 2 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem eight10 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 10 4) : False := by
  have := h1.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 8 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 13 (by decide)
  have := (p.two 10 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 8 (by decide)
  have := p.adjacent 1 (by decide)
  have := (p.two 0 3 10 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.one 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 2 (by decide)
  have := p.period 3 (by decide)
  have := p.period 7 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem eight11 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 11 4) : False := by
  have := h1.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 8 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 5 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 15 (by decide)
  have := p.adjacent 13 (by decide)
  have := p.adjacent 11 (by decide)
  have := p.adjacent 10 (by decide)
  have := p.adjacent 9 (by decide)
  have := p.adjacent 8 (by decide)
  have := p.adjacent 5 (by decide)
  have := (p.two 3 2 7 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 3 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 2 (by decide)
  have := p.period 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem eight12 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 12 4) : False := by
  have := h1.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 1 1 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 8 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 5 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 15 (by decide)
  have := (p.two 13 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 13 (by decide)
  have := (p.two 11 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 11 (by decide)
  have := p.adjacent 10 (by decide)
  have := (p.two 4 3 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 0 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 0 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  have := p.period 5 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem eight13 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 13 4) : False := by
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 8 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.one 13 (by decide)
  have := p.adjacent 13 (by decide)
  have := (p.two 12 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 12 (by decide)
  have := p.adjacent 10 (by decide)
  have := (p.two 4 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 0 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem eight14 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 14 4) : False := by
  have := h1.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 8 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 5 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 15 (by decide)
  have := p.adjacent 14 (by decide)
  have := p.one 13 (by decide)
  have := (p.two 12 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 12 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 12 (by decide)
  have := p.adjacent 8 (by decide)
  have := p.adjacent 5 (by decide)
  have := (p.two 4 1 10 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 0 4 11 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 2 (by decide)
  have := p.period 6 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem eight15 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 8)
    (h1 : Peak x y 16 12 15 4) : False := by
  have := h1.mixed 1 1 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 8 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 5 8 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 15 (by decide)
  have := p.one 13 (by decide)
  have := (p.two 12 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 12 (by decide)
  have := p.adjacent 8 (by decide)
  have := p.adjacent 5 (by decide)
  have := (p.two 4 1 11 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 4 (by decide)
  have := (p.two 3 3 10 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 3 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

theorem eight {i : ℕ} (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (lo : 0 < i) (hi : i < 16) (h : Peak x y 16 12 0 8) (k : Peak x y 16 12 i 4) : False := by
  have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact eight1 p big h k
  · exact eight2 p big h k
  · exact eight3 p big h k
  · exact eight4 p big h k
  · exact eight5 p big h k
  · exact eight6 p big h k
  · exact eight7 p big h k
  · exact eight8 p big h k
  · exact eight9 p big h k
  · exact eight10 p big h k
  · exact eight11 p big h k
  · exact eight12 p big h k
  · exact eight13 p big h k
  · exact eight14 p big h k
  · exact eight15 p big h k

private theorem seven4 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 4 7) : False := by
  have := h1.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 6 7 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 7 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 1 1 (by decide) (by decide) (by decide) (by decide)
  have := p.adjacent 13 (by decide)
  have := p.adjacent 10 (by decide)
  have := p.adjacent 7 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem seven5 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 5 7) : False := by
  have := h1.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := (p.two 0 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem seven11 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 11 7) : False := by
  have := h1.mixed 7 7 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 13 (by decide)
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := (p.two 0 1 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 2 (by decide)
  have := p.period 4 (by decide)
  have := p.period 6 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem seven12 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 12 7) : False := by
  have := h1.mixed 7 7 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 12 1 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 6 7 (by decide) (by decide) (by decide) (by decide)
  have := p.adjacent 9 (by decide)
  have := p.adjacent 6 (by decide)
  have := p.adjacent 3 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 3 (by decide)
  have := p.period 4 (by decide)
  have := p.period 7 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

theorem seven {i : ℕ} (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (possible : i = 4 ∨ i = 5 ∨ i = 11 ∨ i = 12)
    (h : Peak x y 16 12 0 7) (k : Peak x y 16 12 i 7) : False := by
  rcases possible with rfl|rfl|rfl|rfl
  · exact seven4 p big h k
  · exact seven5 p big h k
  · exact seven11 p big h k
  · exact seven12 p big h k

theorem nines3 (p : Wheel x y 15 a 12) (big : 32 ≤ a)
    (h0 : Peak x y 15 12 0 9)
    (h1 : Peak x y 15 12 3 9)
    (e : ∀ j, 6 ≤ j → j ≤ 12 → y (j+1) ≤ x j+2) : False := by
  have := e 12 (by decide) (by decide)
  have := e 6 (by decide) (by decide)
  have := h1.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 4 9 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 9 9 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 1 1 (by decide) (by decide) (by decide) (by decide)
  have := p.adjacent 9 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

theorem nines12 (p : Wheel x y 15 a 12) (big : 32 ≤ a)
    (h0 : Peak x y 15 12 0 9)
    (h1 : Peak x y 15 12 12 9)
    (e : ∀ j, 3 ≤ j → j ≤ 9 → y (j+1) ≤ x j+2) : False := by
  have := e 9 (by decide) (by decide)
  have := e 3 (by decide) (by decide)
  have := h1.mixed 9 9 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 12 1 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 4 9 (by decide) (by decide) (by decide) (by decide)
  have := p.adjacent 6 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 3 (by decide)
  have := p.period 6 (by decide)
  have := p.period 9 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

end SquareFold.Swing.Arcs.Wheel
