module

public import SquareFold.CloseFirst

/-! Arithmetic consequences of the odd-target interval comparisons. -/
@[expose] public section
namespace SquareFold.Swing
variable {x y : ℕ → ℕ}
set_option Elab.async false
set_option maxHeartbeats 6500000

theorem CloseFirst.h13_17_32 {r : ℕ} (p : CloseFirst x y 17 r 12) (total : x 0 + 32 ≤ x 17) :
    r ≤ 6 := by
  apply le_of_not_gt
  intro no
  have := p.mixed 8 5 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 6 7 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 5 5 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 4 4 (by decide) (by decide) (by decide) (by omega)
  have := p.right
  have := p.first
  have := (p.two 0 5 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 0 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have := (p.two 0 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := (p.two 0 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have := p.interleave 13 (by decide)
  have := p.interleave 11 (by decide)
  have := p.next 8 (by decide)
  have := p.interleave 5 (by decide)
  have := p.one 0 (by decide)
  have := p.interleave 0 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem CloseFirst.h13_17_29 {r : ℕ} (p : CloseFirst x y 17 r 12) (total : x 0 + 29 ≤ x 17) :
    r ≤ 7 := by
  apply le_of_not_gt
  intro no
  have := p.mixed 8 8 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 5 8 (by decide) (by decide) (by decide) (by omega)
  have := p.right
  have := p.first
  have := p.next 9 (by decide)
  have := p.interleave 9 (by decide)
  have := p.next 8 (by decide)
  have := p.one 0 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem CloseFirst.h13_16_30 {r : ℕ} (p : CloseFirst x y 16 r 12) (total : x 0 + 30 ≤ x 16) :
    r ≤ 8 := by
  apply le_of_not_gt
  intro no
  have := p.mixed 9 9 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 5 8 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 4 9 (by decide) (by decide) (by decide) (by omega)
  have := p.right
  have := p.first
  have := p.interleave 9 (by decide)
  have := p.next 7 (by decide)
  have := p.interleave 7 (by decide)
  have := p.next 6 (by decide)
  have := p.interleave 6 (by decide)
  have := p.next 5 (by decide)
  have := p.one 0 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem CloseFirst.h13_15_31 {r : ℕ} (p : CloseFirst x y 15 r 12) (total : x 0 + 31 ≤ x 15) :
    r ≤ 9 := by
  apply le_of_not_gt
  intro no
  have := p.mixed 10 10 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 8 8 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 5 8 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 3 10 (by decide) (by decide) (by decide) (by omega)
  have := p.right
  have := p.first
  have := p.next 10 (by decide)
  have := p.interleave 8 (by decide)
  have := p.next 5 (by decide)
  have := p.one 0 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

end SquareFold.Swing
