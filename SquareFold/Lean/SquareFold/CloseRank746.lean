module

public import SquareFold.CloseWheel
public import SquareFold.CloseRanks

/-! Cyclic prefix inequalities for three large groups. -/
@[expose] public section
namespace SquareFold.Swing.Arcs.Wheel
variable {x y : ℕ → ℕ} {a : ℕ}
set_option maxHeartbeats 8500000
set_option Elab.async false

private theorem three746_1_4 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 1 4)
    (h2 : Peak x y 16 12 4 6) : False := by
  have := h2.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.first
  have := p.adjacent 15 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three746_1_5 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 1 4)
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

private theorem three746_1_12 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 1 4)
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

private theorem three746_2_4 (p : Wheel x y 16 a 12) (_big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 2 4)
    (h2 : Peak x y 16 12 4 6) : False := by
  have := h2.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.first
  have := p.adjacent 15 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.adjacent 1 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 3 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three746_2_5 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 2 4)
    (h2 : Peak x y 16 12 5 6) : False := by
  have := h2.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.first
  have := h0.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := (p.two 9 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 3 (by decide)
  have := p.one 0 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 5 (by decide)
  have := p.period 6 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three746_3_4 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 3 4)
    (h2 : Peak x y 16 12 4 6) : False := by
  have := h2.mixed 12 1 (by decide) (by decide) (by decide) (by decide)
  have := h2.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h2.mixed 6 6 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 7 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 13 (by decide)
  have := p.adjacent 10 (by decide)
  have := p.adjacent 3 (by decide)
  have := (p.two 0 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 4 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three746_3_5 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 3 4)
    (h2 : Peak x y 16 12 5 6) : False := by
  have := h2.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h1.first
  have := h0.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := (p.two 9 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 3 (by decide)
  have := p.adjacent 2 (by decide)
  have := p.one 0 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 5 (by decide)
  have := p.period 6 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three746_4_5 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (_h1 : Peak x y 16 12 4 4)
    (h2 : Peak x y 16 12 5 6) : False := by
  have := h2.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h2.mixed 8 5 (by decide) (by decide) (by decide) (by decide)
  have := h2.first
  have := h0.mixed 5 5 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 2 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 15 (by decide)
  have := (p.two 9 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 2 (by decide)
  have := p.adjacent 0 (by decide)
  have := p.period 0 (by decide)
  have := p.period 1 (by decide)
  have := p.period 3 (by decide)
  have := p.period 5 (by decide)
  have := p.period 6 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three746_10_11 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 10 4)
    (h2 : Peak x y 16 12 11 6) : False := by
  have := h2.first
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 10 3 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 7 7 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 4 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.first
  have := p.adjacent 13 (by decide)
  have := p.adjacent 7 (by decide)
  have := (p.two 0 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.adjacent 0 (by decide)
  have := p.period 1 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private theorem three746_11_12 (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (h0 : Peak x y 16 12 0 7)
    (h1 : Peak x y 16 12 11 4)
    (h2 : Peak x y 16 12 12 6) : False := by
  have := h2.first
  have := h1.mixed 3 3 (by decide) (by decide) (by decide) (by decide)
  have := h1.first
  have := h0.mixed 11 2 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 9 4 (by decide) (by decide) (by decide) (by decide)
  have := h0.mixed 6 7 (by decide) (by decide) (by decide) (by decide)
  have := p.adjacent 14 (by decide)
  have := p.adjacent 12 (by decide)
  have := p.adjacent 9 (by decide)
  have := (p.two 2 4 7 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := p.period 2 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  grind (splits := 24) only

private def three746Ranks : List (ℕ × ℕ) :=
  [(1, 4), (1, 5), (1, 12), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (10, 11), (11, 12)]

private theorem three746List : covers 7 4 6 three746Ranks = true := by decide +kernel

theorem three746 {i j : ℕ} (p : Wheel x y 16 a 12) (big : 31 ≤ a)
    (mid : i < j) (hi : j < 16) (q : threeOK 7 4 6 i j = true)
    (h : Peak x y 16 12 0 7) (k : Peak x y 16 12 i 4) (f : Peak x y 16 12 j 6) : False := by
  have ranks := covered three746List mid hi q
  simp only [three746Ranks,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ranks
  rcases ranks with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact three746_1_4 p big h k f
  · exact three746_1_5 p big h k f
  · exact three746_1_12 p big h k f
  · exact three746_2_4 p big h k f
  · exact three746_2_5 p big h k f
  · exact three746_3_4 p big h k f
  · exact three746_3_5 p big h k f
  · exact three746_4_5 p big h k f
  · exact three746_10_11 p big h k f
  · exact three746_11_12 p big h k f

end SquareFold.Swing.Arcs.Wheel
