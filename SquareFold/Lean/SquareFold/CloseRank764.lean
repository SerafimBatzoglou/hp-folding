module

public import SquareFold.CloseWheel
public import SquareFold.CloseRanks

/-! Cyclic prefix inequalities for three large groups. -/
@[expose] public section
namespace SquareFold.Swing.Arcs.Wheel
variable {x y : ℕ → ℕ} {a : ℕ}
set_option maxHeartbeats 8500000
set_option Elab.async false

private theorem three764_4_5 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 4 6)
    (h2 : Peak x y 16 12 5 4) : False := by
  have := h2.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.first
  have := h0.mixed 7 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := p.adjacent 7 (by decide)
  have := p.adjacent 5 (by decide)
  have := (p.two 4 1 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 2 (by decide)
  have := p.period 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three764_4_15 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 4 6)
    (h2 : Peak x y 16 12 15 4) : False := by
  have := h2.first
  have := h1.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 7 (by decide) (by decide) (by decide) (by decide)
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

private theorem three764_5_6 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 5 6)
    (h2 : Peak x y 16 12 6 4) : False := by
  have := h2.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.first
  have := h0.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 6 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 9 (by decide)
  have := (p.two 5 1 8 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 3 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three764_11_12 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 11 6)
    (_h2 : Peak x y 16 12 12 4) : False := by
  have := h1.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 14 (by decide)
  have := (p.two 11 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 2 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three764_11_13 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 11 6)
    (h2 : Peak x y 16 12 13 4) : False := by
  have := h2.first
  have := h1.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 10 (by decide)
  have := p.adjacent 7 (by decide)
  have := (p.two 0 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three764_11_14 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 11 6)
    (h2 : Peak x y 16 12 14 4) : False := by
  have := h2.first
  have := h1.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := (p.two 11 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 2 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three764_11_15 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 11 6)
    (_h2 : Peak x y 16 12 15 4) : False := by
  have := h1.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 14 (by decide)
  have := (p.two 11 1 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.adjacent 1 (by decide)
  have := p.period 0 (by decide)
  have := p.period 2 (by decide)
  have := p.period 4 (by decide)
  have := p.period 8 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three764_12_13 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 12 6)
    (h2 : Peak x y 16 12 13 4) : False := by
  have := h2.first
  have := h1.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 1 1 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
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

private theorem three764_12_14 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 12 6)
    (h2 : Peak x y 16 12 14 4) : False := by
  have := h2.first
  have := h1.mixed 7 6 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h1.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 3 (by decide)
  have := p.adjacent 1 (by decide)
  have := (p.two 0 1 7 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.period 0 (by decide)
  have := p.period 2 (by decide)
  have := p.period 3 (by decide)
  have := p.period 4 (by decide)
  have := p.period 7 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three764_12_15 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 12 6)
    (h2 : Peak x y 16 12 15 4) : False := by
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

private def three764Ranks : List (ℕ × ℕ) :=
  [(4, 5), (4, 15), (5, 6), (11, 12), (11, 13), (11, 14), (11, 15), (12, 13), (12, 14), (12, 15)]

private theorem three764List : covers 7 6 4 three764Ranks = true := by decide +kernel

theorem three764 {i j : ℕ} (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (mid : i < j) (hi : j < 16) (q : threeOK 7 6 4 i j = true)
    (h : Peak x y 16 12 0 7) (k : Peak x y 16 12 i 6) (f : Peak x y 16 12 j 4) : False := by
  have ranks := covered three764List mid hi q
  simp only [three764Ranks,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ranks
  rcases ranks with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact three764_4_5 p big h k f
  · exact three764_4_15 p big h k f
  · exact three764_5_6 p big h k f
  · exact three764_11_12 p big h k f
  · exact three764_11_13 p big h k f
  · exact three764_11_14 p big h k f
  · exact three764_11_15 p big h k f
  · exact three764_12_13 p big h k f
  · exact three764_12_14 p big h k f
  · exact three764_12_15 p big h k f

end SquareFold.Swing.Arcs.Wheel
