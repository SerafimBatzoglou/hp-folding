module

public import SquareFold.ArcPeak

/-! Center caps for the two equal-score requests with a 16-match
threshold, and one empty arc obstruction at 22 midpoints. -/
@[expose] public section
namespace SquareFold.Swing
set_option maxHeartbeats 4000000
variable {x : ℕ → ℕ} {t : ℕ}

theorem FirstSlot.peak22_40 (p : FirstSlot x 22 t 15) (total : x 0 + 40 ≤ x 22) :
    t ≤ 8 := by
  apply Classical.byContradiction
  intro no
  have := p.first
  have := p.right
  have := p.mixed 9 9 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 7 9 (by decide) (by decide) (by decide) (by omega)
  have := p.two 0 7 2 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 0 7 1 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 0 5 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 0 1 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 0 (by decide)
  have := p.mono 0 1 (by decide) (by decide)
  have := p.mono 1 5 (by decide) (by decide)
  have := p.mono 5 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 12 (by decide) (by decide)
  have := p.mono 12 14 (by decide) (by decide)
  have := p.mono 14 16 (by decide) (by decide)
  have := p.mono 16 17 (by decide) (by decide)
  have := p.mono 17 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem FirstSlot.peak22_38 (p : FirstSlot x 22 t 15) (total : x 0 + 38 ≤ x 22) :
    t ≤ 9 := by
  apply Classical.byContradiction
  intro no
  have := p.first
  have := p.right
  have := p.mixed 10 10 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 9 9 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 6 10 (by decide) (by decide) (by decide) (by omega)
  have := p.two 0 7 2 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 0 7 1 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 0 (by decide)
  have := p.mono 0 1 (by decide) (by decide)
  have := p.mono 1 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 13 (by decide) (by decide)
  have := p.mono 13 16 (by decide) (by decide)
  have := p.mono 16 17 (by decide) (by decide)
  have := p.mono 17 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem FirstSlot.peak21_39 (p : FirstSlot x 21 t 15) (total : x 0 + 39 ≤ x 21) :
    t ≤ 9 := by
  apply Classical.byContradiction
  intro no
  have := p.first
  have := p.right
  have := p.mixed 10 10 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 6 10 (by decide) (by decide) (by decide) (by omega)
  have := p.one 0 (by decide)
  have := p.mono 0 1 (by decide) (by decide)
  have := p.mono 1 6 (by decide) (by decide)
  have := p.mono 6 10 (by decide) (by decide)
  have := p.mono 10 12 (by decide) (by decide)
  have := p.mono 12 16 (by decide) (by decide)
  have := p.mono 16 21 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem FirstSlot.peak19_41 (p : FirstSlot x 19 t 15) (total : x 0 + 41 ≤ x 19) :
    t ≤ 12 := by
  apply Classical.byContradiction
  intro no
  have := p.first
  have := p.right
  have := p.mixed 12 12 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 4 12 (by decide) (by decide) (by decide) (by omega)
  have := p.two 0 1 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 0 (by decide)
  have := p.mono 0 1 (by decide) (by decide)
  have := p.mono 1 4 (by decide) (by decide)
  have := p.mono 4 8 (by decide) (by decide)
  have := p.mono 8 12 (by decide) (by decide)
  have := p.mono 12 16 (by decide) (by decide)
  have := p.mono 16 19 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem Windows.seven (p : Windows x 22 15) (total : x 0 + 39 ≤ x 22)
    (gap : x 6 = x 0) : False := by
  have := p.two 14 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 13 6 2 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 13 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 13 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 6 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 10 5 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 7 2 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 7 1 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 5 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 15 (by decide)
  have := p.one 13 (by decide)
  have := p.one 6 (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 10 (by decide) (by decide)
  have := p.mono 10 13 (by decide) (by decide)
  have := p.mono 13 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 19 (by decide) (by decide)
  have := p.mono 19 20 (by decide) (by decide)
  have := p.mono 20 22 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

end SquareFold.Swing
