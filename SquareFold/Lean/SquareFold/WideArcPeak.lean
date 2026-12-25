module

public import SquareFold.ArcPeak

/-! A full first slot against 16 pairs of partners. Each comparison
uses all centers with losses at the two ends of the other interval. -/
@[expose] public section
namespace SquareFold.Swing.FirstSlot
variable {x : ℕ → ℕ} {t : ℕ}

theorem peak19_39 (p : FirstSlot x 19 t 15) (a : x 0 + 39 ≤ x 19) : t ≤ 14 := by
  apply Classical.byContradiction
  intro no
  have := p.first
  have := p.left
  have := p.right
  have := p.mixed 3 13 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 7 9 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 11 11 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 15 15 (by decide) (by decide) (by decide) (by omega)
  have := p.mono 0 1 (by decide) (by decide)
  have := p.mono 1 3 (by decide) (by decide)
  have := p.mono 3 4 (by decide) (by decide)
  have := p.mono 4 7 (by decide) (by decide)
  have := p.mono 7 11 (by decide) (by decide)
  have := p.mono 11 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  have := p.mono 16 19 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

theorem peak20_38 (p : FirstSlot x 20 t 15) (a : x 0 + 38 ≤ x 20) : t ≤ 13 := by
  apply Classical.byContradiction
  intro no
  have := p.first
  have := p.left
  have := p.right
  have := p.mixed 2 14 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 6 10 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 11 11 (by decide) (by decide) (by decide) (by omega)
  have := p.mono 0 1 (by decide) (by decide)
  have := p.mono 1 2 (by decide) (by decide)
  have := p.mono 2 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 11 (by decide) (by decide)
  have := p.mono 11 16 (by decide) (by decide)
  have := p.mono 16 20 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

theorem peak20_39 (p : FirstSlot x 20 t 15) (a : x 0 + 39 ≤ x 20) : t ≤ 11 := by
  apply Classical.byContradiction
  intro no
  have := p.first
  have := p.left
  have := p.right
  have := p.mixed 4 12 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 6 10 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 11 11 (by decide) (by decide) (by decide) (by omega)
  have := p.two 0 4 2 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.mono 0 1 (by decide) (by decide)
  have := p.mono 1 4 (by decide) (by decide)
  have := p.mono 4 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 9 (by decide) (by decide)
  have := p.mono 9 11 (by decide) (by decide)
  have := p.mono 11 16 (by decide) (by decide)
  have := p.mono 16 20 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

theorem peak21_37 (p : FirstSlot x 21 t 15) (a : x 0 + 37 ≤ x 21) : t ≤ 10 := by
  apply Classical.byContradiction
  intro no
  have := p.first
  have := p.left
  have := p.right
  have := p.mixed 5 11 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 11 11 (by decide) (by decide) (by decide) (by omega)
  have := p.mono 0 1 (by decide) (by decide)
  have := p.mono 1 5 (by decide) (by decide)
  have := p.mono 5 6 (by decide) (by decide)
  have := p.mono 6 11 (by decide) (by decide)
  have := p.mono 11 16 (by decide) (by decide)
  have := p.mono 16 17 (by decide) (by decide)
  have := p.mono 17 21 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at *
  omega

end SquareFold.Swing.FirstSlot
