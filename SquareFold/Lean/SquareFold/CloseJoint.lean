module

public import SquareFold.CloseWheel

/-! Cyclic prefix inequalities for two large groups. -/
@[expose] public section
namespace SquareFold.Swing.Arcs.Wheel
variable {x y : ℕ → ℕ} {a : ℕ}
set_option maxHeartbeats 8500000
set_option Elab.async false

private theorem joint4 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (flat : x 4 = x 0)
    (h0 : Peak x y 16 12 4 5) : False := by
  have := h0.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := (p.two 4 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.one 4 (by decide)
  have := p.period 0 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem joint5 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (flat : x 4 = x 0)
    (h0 : Peak x y 16 12 5 5) : False := by
  have := h0.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 13 (by decide)
  have := (p.two 9 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.one 5 (by decide)
  have := p.adjacent 5 (by decide)
  have := (p.two 4 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 2 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.one 4 (by decide)
  have := p.adjacent 4 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 5 (by decide)
  have := p.period 6 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem joint6 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (flat : x 4 = x 0)
    (h0 : Peak x y 16 12 6 5) : False := by
  have := h0.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 14 (by decide)
  have := p.adjacent 13 (by decide)
  have := (p.two 8 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 7 (by decide)
  have := (p.two 6 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 2 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.one 6 (by decide)
  have := p.adjacent 6 (by decide)
  have := p.one 5 (by decide)
  have := (p.two 4 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 3 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.one 4 (by decide)
  have := p.adjacent 4 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 2 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem joint7 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (flat : x 4 = x 0)
    (h0 : Peak x y 16 12 7 5) : False := by
  have := h0.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 1 1 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 12 (by decide)
  have := (p.two 11 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 11 (by decide)
  have := (p.two 7 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.one 7 (by decide)
  have := p.adjacent 7 (by decide)
  have := p.one 4 (by decide)
  have := p.period 0 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem joint8 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (flat : x 4 = x 0)
    (h0 : Peak x y 16 12 8 5) : False := by
  have := h0.mixed 12 1 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 12 (by decide)
  have := p.adjacent 9 (by decide)
  have := (p.two 8 4 10 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.one 8 (by decide)
  have := p.adjacent 8 (by decide)
  have := (p.two 6 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 6 (by decide)
  have := (p.two 5 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.one 5 (by decide)
  have := p.adjacent 5 (by decide)
  have := (p.two 4 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 4 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 4 (by decide)
  have := p.period 0 (by decide)
  have := p.period 4 (by decide)
  have := p.period 5 (by decide)
  have := p.period 6 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem joint9 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (flat : x 4 = x 0)
    (h0 : Peak x y 16 12 9 5) : False := by
  have := h0.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 12 (by decide)
  have := p.adjacent 11 (by decide)
  have := p.adjacent 10 (by decide)
  have := (p.two 8 4 10 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.one 8 (by decide)
  have := p.adjacent 8 (by decide)
  have := (p.two 6 4 11 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 4 11 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 6 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 6 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.one 6 (by decide)
  have := p.adjacent 6 (by decide)
  have := (p.two 5 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 5 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 4 (by decide)
  have := p.period 0 (by decide)
  have := p.period 4 (by decide)
  have := p.period 5 (by decide)
  have := p.period 6 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem joint10 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (flat : x 4 = x 0)
    (h0 : Peak x y 16 12 10 5) : False := by
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 15 (by decide)
  have := p.adjacent 14 (by decide)
  have := p.adjacent 11 (by decide)
  have := (p.two 10 4 11 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 10 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 10 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 10 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 10 1 10 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.one 10 (by decide)
  have := p.adjacent 10 (by decide)
  have := (p.two 9 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 9 (by decide)
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 7 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.one 7 (by decide)
  have := p.adjacent 4 (by decide)
  have := p.adjacent 3 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 3 (by decide)
  have := p.period 4 (by decide)
  have := p.period 7 (by decide)
  have := p.period 8 (by decide)
  have := p.period 9 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem joint11 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (flat : x 4 = x 0)
    (h0 : Peak x y 16 12 11 5) : False := by
  have := h0.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 1 1 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 15 (by decide)
  have := p.adjacent 13 (by decide)
  have := (p.two 11 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 11 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.one 11 (by decide)
  have := (p.two 10 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 3 3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 9 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.one 9 (by decide)
  have := p.adjacent 9 (by decide)
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.one 8 (by decide)
  have := (p.two 7 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 4 (by decide)
  have := p.adjacent 3 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 3 (by decide)
  have := p.period 4 (by decide)
  have := p.period 7 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem joint12 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (flat : x 4 = x 0)
    (h0 : Peak x y 16 12 12 5) : False := by
  have := h0.mixed 12 1 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 15 (by decide)
  have := p.one 12 (by decide)
  have := p.one 11 (by decide)
  have := (p.two 10 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 9 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 8 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 8 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 4 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 4 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  have := p.period 12 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem joint13 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (flat : x 4 = x 0)
    (h0 : Peak x y 16 12 13 5) : False := by
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 15 (by decide)
  have := p.adjacent 14 (by decide)
  have := p.one 12 (by decide)
  have := p.adjacent 12 (by decide)
  have := p.one 11 (by decide)
  have := (p.two 10 4 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 10 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.one 10 (by decide)
  have := p.adjacent 6 (by decide)
  have := (p.two 4 3 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 2 8 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.period 0 (by decide)
  have := p.period 2 (by decide)
  have := p.period 6 (by decide)
  have := p.period 7 (by decide)
  have := p.period 10 (by decide)
  have := p.period 11 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem joint14 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (flat : x 4 = x 0)
    (h0 : Peak x y 16 12 14 5) : False := by
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.one 12 (by decide)
  have := (p.two 11 4 1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.one 11 (by decide)
  have := (p.two 7 4 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 7 (by decide)
  have := (p.two 4 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 4 3 8 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 3 (by decide)
  have := p.period 0 (by decide)
  have := p.period 3 (by decide)
  have := p.period 7 (by decide)
  have := p.period 8 (by decide)
  have := p.period 11 (by decide)
  have := p.period 12 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem joint15 (p : Wheel x y 16 a 12) (big : 32 ≤ a)
    (flat : x 4 = x 0)
    (h0 : Peak x y 16 12 15 5) : False := by
  have := h0.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := (p.two 15 1 5 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.one 12 (by decide)
  have := p.period 0 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  have := p.period 12 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

theorem joint {i : ℕ} (p : Wheel x y 16 a 12) (big : 32 ≤ a) (flat : x 4 = x 0)
    (lo : 4 ≤ i) (hi : i < 16) (h : Peak x y 16 12 i 5) : False := by
  have : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact joint4 p big flat h
  · exact joint5 p big flat h
  · exact joint6 p big flat h
  · exact joint7 p big flat h
  · exact joint8 p big flat h
  · exact joint9 p big flat h
  · exact joint10 p big flat h
  · exact joint11 p big flat h
  · exact joint12 p big flat h
  · exact joint13 p big flat h
  · exact joint14 p big flat h
  · exact joint15 p big flat h

end SquareFold.Swing.Arcs.Wheel
