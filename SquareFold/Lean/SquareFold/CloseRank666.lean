module

public import SquareFold.CloseWheel
public import SquareFold.CloseRanks

/-! Cyclic prefix inequalities for three large groups. -/
@[expose] public section
namespace SquareFold.Swing.Arcs.Wheel
variable {x y : ℕ → ℕ} {a : ℕ}
set_option maxHeartbeats 8500000
set_option Elab.async false

private theorem three666_1_2 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 1 6)
    (h2 : Peak x y 16 12 2 6) : False := by
  have := h2.first
  have := h1.first
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.one 0 (by decide)
  have := p.adjacent 0 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_1_3 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 1 6)
    (h2 : Peak x y 16 12 3 6) : False := by
  have := h2.first
  have := h1.first
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.one 0 (by decide)
  have := p.adjacent 0 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_1_4 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 1 6)
    (h2 : Peak x y 16 12 4 6) : False := by
  have := h2.mixed 12 1 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_1_5 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 1 6)
    (h2 : Peak x y 16 12 5 6) : False := by
  have := h2.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_1_6 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 1 6)
    (h2 : Peak x y 16 12 6 6) : False := by
  have := h2.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 9 (by decide)
  have := (p.two 6 1 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 3 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_1_11 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 1 6)
    (h2 : Peak x y 16 12 11 6) : False := by
  have := h2.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_1_12 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 1 6)
    (h2 : Peak x y 16 12 12 6) : False := by
  have := h2.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_1_13 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 1 6)
    (h2 : Peak x y 16 12 13 6) : False := by
  have := h2.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.mixed 12 1 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 10 (by decide)
  have := p.adjacent 7 (by decide)
  have := (p.two 0 4 10 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_1_14 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 1 6)
    (h2 : Peak x y 16 12 14 6) : False := by
  have := h2.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_1_15 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 1 6)
    (h2 : Peak x y 16 12 15 6) : False := by
  have := h2.mixed 1 1 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_2_3 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 2 6)
    (h2 : Peak x y 16 12 3 6) : False := by
  have := h2.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h2.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.first
  have := h0.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 13 (by decide)
  have := p.adjacent 3 (by decide)
  have := (p.two 0 1 6 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.one 0 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_2_4 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 2 6)
    (h2 : Peak x y 16 12 4 6) : False := by
  have := h2.mixed 12 1 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_2_5 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 2 6)
    (h2 : Peak x y 16 12 5 6) : False := by
  have := h2.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.first
  have := h0.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := (p.two 2 1 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.one 0 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_2_6 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 2 6)
    (h2 : Peak x y 16 12 6 6) : False := by
  have := h2.first
  have := h1.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 9 (by decide)
  have := (p.two 6 1 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 3 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.one 0 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_2_12 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 2 6)
    (h2 : Peak x y 16 12 12 6) : False := by
  have := h2.first
  have := h1.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := p.adjacent 9 (by decide)
  have := p.adjacent 3 (by decide)
  have := (p.two 2 4 7 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 2 (by decide)
  have := p.one 0 (by decide)
  have := p.period 0 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_2_13 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 2 6)
    (h2 : Peak x y 16 12 13 6) : False := by
  have := h2.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 10 (by decide)
  have := p.adjacent 7 (by decide)
  have := p.one 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_2_14 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 2 6)
    (h2 : Peak x y 16 12 14 6) : False := by
  have := h2.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_2_15 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 2 6)
    (h2 : Peak x y 16 12 15 6) : False := by
  have := h2.mixed 1 1 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_3_4 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 3 6)
    (h2 : Peak x y 16 12 4 6) : False := by
  have := h2.mixed 12 1 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 9 (by decide)
  have := p.adjacent 6 (by decide)
  have := (p.two 4 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_3_5 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 3 6)
    (h2 : Peak x y 16 12 5 6) : False := by
  have := h2.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.first
  have := h0.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := (p.two 3 1 6 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.one 0 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_3_6 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 3 6)
    (h2 : Peak x y 16 12 6 6) : False := by
  have := h2.first
  have := h1.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 9 (by decide)
  have := (p.two 6 1 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 1 (by decide)
  have := p.one 0 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_3_13 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 3 6)
    (h2 : Peak x y 16 12 13 6) : False := by
  have := h2.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 10 (by decide)
  have := p.adjacent 7 (by decide)
  have := p.one 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_3_14 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 3 6)
    (h2 : Peak x y 16 12 14 6) : False := by
  have := h2.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h2.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 9 (by decide)
  have := p.adjacent 6 (by decide)
  have := (p.two 3 1 10 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 3 (by decide)
  have := p.period 4 (by decide)
  have := p.period 7 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_3_15 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 3 6)
    (h2 : Peak x y 16 12 15 6) : False := by
  have := h2.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h2.mixed 1 1 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 9 (by decide)
  have := p.adjacent 6 (by decide)
  have := (p.two 3 1 10 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 3 (by decide)
  have := p.period 4 (by decide)
  have := p.period 7 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_4_5 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 4 6)
    (h2 : Peak x y 16 12 5 6) : False := by
  have := h2.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h2.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.first
  have := h0.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 15 (by decide)
  have := (p.two 9 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 2 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 3 (by decide)
  have := p.period 4 (by decide)
  have := p.period 5 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_4_6 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 4 6)
    (h2 : Peak x y 16 12 6 6) : False := by
  have := h2.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h2.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 13 (by decide)
  have := p.adjacent 10 (by decide)
  have := p.adjacent 9 (by decide)
  have := p.adjacent 7 (by decide)
  have := (p.two 6 1 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 3 (by decide)
  have := p.one 0 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 5 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_4_14 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 4 6)
    (h2 : Peak x y 16 12 14 6) : False := by
  have := h2.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h2.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := p.adjacent 13 (by decide)
  have := p.adjacent 10 (by decide)
  have := p.adjacent 7 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  have := p.period 5 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_4_15 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 4 6)
    (h2 : Peak x y 16 12 15 6) : False := by
  have := h2.first
  have := h1.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 13 (by decide)
  have := p.adjacent 10 (by decide)
  have := (p.two 3 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_5_6 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (_h1 : Peak x y 16 12 5 6)
    (h2 : Peak x y 16 12 6 6) : False := by
  have := h2.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h0.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 9 (by decide)
  have := (p.two 6 1 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 3 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_5_15 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 5 6)
    (h2 : Peak x y 16 12 15 6) : False := by
  have := h2.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h2.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := (p.two 0 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 2 (by decide)
  have := p.period 4 (by decide)
  have := p.period 5 (by decide)
  have := p.period 6 (by decide)
  have := p.period 9 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_10_11 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 10 6)
    (_h2 : Peak x y 16 12 11 6) : False := by
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 13 (by decide)
  have := p.adjacent 7 (by decide)
  have := (p.two 0 4 7 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_10_12 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 10 6)
    (h2 : Peak x y 16 12 12 6) : False := by
  have := h2.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 13 (by decide)
  have := p.adjacent 7 (by decide)
  have := (p.two 0 4 7 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_10_13 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 10 6)
    (h2 : Peak x y 16 12 13 6) : False := by
  have := h2.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 7 (by decide)
  have := p.one 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_10_14 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 10 6)
    (h2 : Peak x y 16 12 14 6) : False := by
  have := h2.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 13 (by decide)
  have := p.adjacent 7 (by decide)
  have := (p.two 0 4 7 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_10_15 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 10 6)
    (h2 : Peak x y 16 12 15 6) : False := by
  have := h2.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 13 (by decide)
  have := p.adjacent 7 (by decide)
  have := (p.two 0 4 7 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_11_12 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 11 6)
    (h2 : Peak x y 16 12 12 6) : False := by
  have := h2.first
  have := h1.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 14 (by decide)
  have := (p.two 4 4 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 2 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_11_13 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 11 6)
    (h2 : Peak x y 16 12 13 6) : False := by
  have := h2.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 10 (by decide)
  have := p.adjacent 7 (by decide)
  have := (p.two 0 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_11_14 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 11 6)
    (h2 : Peak x y 16 12 14 6) : False := by
  have := h2.first
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := (p.two 14 1 6 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 1 (by decide)
  have := p.one 0 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 2 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_11_15 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 11 6)
    (h2 : Peak x y 16 12 15 6) : False := by
  have := h2.first
  have := h1.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := (p.two 15 1 5 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 14 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 2 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_12_13 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 12 6)
    (h2 : Peak x y 16 12 13 6) : False := by
  have := h2.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.mixed 1 1 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 10 (by decide)
  have := p.adjacent 7 (by decide)
  have := (p.two 0 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_12_14 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 12 6)
    (h2 : Peak x y 16 12 14 6) : False := by
  have := h2.first
  have := h1.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 1 (by decide)
  have := (p.two 0 1 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.period 0 (by decide)
  have := p.period 2 (by decide)
  have := p.period 3 (by decide)
  have := p.period 4 (by decide)
  have := p.period 7 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_12_15 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 12 6)
    (h2 : Peak x y 16 12 15 6) : False := by
  have := h2.first
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_13_14 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 13 6)
    (h2 : Peak x y 16 12 14 6) : False := by
  have := h2.first
  have := h1.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 14 (by decide)
  have := p.one 13 (by decide)
  have := p.adjacent 13 (by decide)
  have := p.adjacent 3 (by decide)
  have := (p.two 0 1 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 3 (by decide)
  have := p.period 4 (by decide)
  have := p.period 7 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_13_15 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 13 6)
    (h2 : Peak x y 16 12 15 6) : False := by
  have := h2.first
  have := h1.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three666_14_15 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 6)
    (h1 : Peak x y 16 12 14 6)
    (h2 : Peak x y 16 12 15 6) : False := by
  have := h2.first
  have := h1.mixed 1 1 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private def three666Ranks : List (ℕ × ℕ) :=
  [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (2, 3), (2, 4), (2, 5), (2, 6), (2, 12), (2, 13), (2, 14), (2, 15), (3, 4), (3, 5), (3, 6), (3, 13), (3, 14), (3, 15), (4, 5), (4, 6), (4, 14), (4, 15), (5, 6), (5, 15), (10, 11), (10, 12), (10, 13), (10, 14), (10, 15), (11, 12), (11, 13), (11, 14), (11, 15), (12, 13), (12, 14), (12, 15), (13, 14), (13, 15), (14, 15)]

private theorem three666List : covers 6 6 6 three666Ranks = true := by decide +kernel

theorem three666 {i j : ℕ} (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (mid : i < j) (hi : j < 16) (q : threeOK 6 6 6 i j = true)
    (h : Peak x y 16 12 0 6) (k : Peak x y 16 12 i 6) (f : Peak x y 16 12 j 6) : False := by
  have ranks := covered three666List mid hi q
  simp only [three666Ranks,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ranks
  rcases ranks with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact three666_1_2 p big h k f
  · exact three666_1_3 p big h k f
  · exact three666_1_4 p big h k f
  · exact three666_1_5 p big h k f
  · exact three666_1_6 p big h k f
  · exact three666_1_11 p big h k f
  · exact three666_1_12 p big h k f
  · exact three666_1_13 p big h k f
  · exact three666_1_14 p big h k f
  · exact three666_1_15 p big h k f
  · exact three666_2_3 p big h k f
  · exact three666_2_4 p big h k f
  · exact three666_2_5 p big h k f
  · exact three666_2_6 p big h k f
  · exact three666_2_12 p big h k f
  · exact three666_2_13 p big h k f
  · exact three666_2_14 p big h k f
  · exact three666_2_15 p big h k f
  · exact three666_3_4 p big h k f
  · exact three666_3_5 p big h k f
  · exact three666_3_6 p big h k f
  · exact three666_3_13 p big h k f
  · exact three666_3_14 p big h k f
  · exact three666_3_15 p big h k f
  · exact three666_4_5 p big h k f
  · exact three666_4_6 p big h k f
  · exact three666_4_14 p big h k f
  · exact three666_4_15 p big h k f
  · exact three666_5_6 p big h k f
  · exact three666_5_15 p big h k f
  · exact three666_10_11 p big h k f
  · exact three666_10_12 p big h k f
  · exact three666_10_13 p big h k f
  · exact three666_10_14 p big h k f
  · exact three666_10_15 p big h k f
  · exact three666_11_12 p big h k f
  · exact three666_11_13 p big h k f
  · exact three666_11_14 p big h k f
  · exact three666_11_15 p big h k f
  · exact three666_12_13 p big h k f
  · exact three666_12_14 p big h k f
  · exact three666_12_15 p big h k f
  · exact three666_13_14 p big h k f
  · exact three666_13_15 p big h k f
  · exact three666_14_15 p big h k f

end SquareFold.Swing.Arcs.Wheel
