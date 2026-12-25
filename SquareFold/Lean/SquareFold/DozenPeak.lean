module

public import SquareFold.Guarded

/-! Center and occupied slot exclusions at twelve matches. -/
@[expose] public section
namespace SquareFold.Swing
variable {x : ℕ → ℕ}
set_option maxHeartbeats 7000000
set_option Elab.async false

theorem FirstSlot.dozen16 {t : ℕ} (p : FirstSlot x 16 t 11) (total : x 0 + 28 ≤ x 16) :
    t ≤ 7 := by
  apply Classical.byContradiction
  intro no
  have := p.first
  have := p.mixed 7 7 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 4 8 (by decide) (by decide) (by decide) (by omega)
  have := p.right
  have := p.two 0 4 2 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 0 (by decide)
  have := p.mono 0 1 (by decide) (by decide)
  have := p.mono 1 4 (by decide) (by decide)
  have := p.mono 4 5 (by decide) (by decide)
  have := p.mono 5 7 (by decide) (by decide)
  have := p.mono 7 9 (by decide) (by decide)
  have := p.mono 9 12 (by decide) (by decide)
  have := p.mono 12 16 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem FirstSlot.dozen15 {t : ℕ} (p : FirstSlot x 15 t 11) (total : x 0 + 29 ≤ x 15) :
    t ≤ 7 := by
  apply Classical.byContradiction
  intro no
  have := p.first
  have := p.mixed 8 8 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 4 8 (by decide) (by decide) (by decide) (by omega)
  have := p.right
  have := p.one 0 (by decide)
  have := p.mono 0 1 (by decide) (by decide)
  have := p.mono 1 4 (by decide) (by decide)
  have := p.mono 4 8 (by decide) (by decide)
  have := p.mono 8 12 (by decide) (by decide)
  have := p.mono 12 15 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem FirstSlot.dozen14 {t : ℕ} (p : FirstSlot x 14 t 11) (total : x 0 + 31 ≤ x 14) :
    t ≤ 10 := by
  apply Classical.byContradiction
  intro no
  have := p.first
  have := p.mixed 11 11 (by decide) (by decide) (by decide) (by omega)
  have := p.mixed 2 10 (by decide) (by decide) (by decide) (by omega)
  have := p.two 0 1 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 0 1 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 0 (by decide)
  have := p.mono 0 1 (by decide) (by decide)
  have := p.mono 1 2 (by decide) (by decide)
  have := p.mono 2 3 (by decide) (by decide)
  have := p.mono 3 5 (by decide) (by decide)
  have := p.mono 5 8 (by decide) (by decide)
  have := p.mono 8 11 (by decide) (by decide)
  have := p.mono 11 14 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem Windows.dozenSix (p : Windows x 16 11) (total : x 0 + 29 ≤ x 16)
    (start : x 5 = x 0) : False := by
  have := p.two 10 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 9 5 2 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 7 4 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 5 1 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 4 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 5 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 11 (by decide)
  have := p.one 10 (by decide)
  have := p.one 5 (by decide)
  have := p.mono 0 5 (by decide) (by decide)
  have := p.mono 5 7 (by decide) (by decide)
  have := p.mono 7 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 14 (by decide) (by decide)
  have := p.mono 14 15 (by decide) (by decide)
  have := p.mono 15 16 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub] at *
  omega

theorem Guarded.five0 (p : Guarded x 16 11 0) (total : x 0 + 30 ≤ x 16)
    (start : x 4 = x 0) : False := by
  have := p.two 10 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 9 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 7 4 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 5 2 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 5 1 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 3 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 11 (by decide)
  have := p.one 9 (by decide)
  have := p.one 4 (by decide)
  have := p.mono 0 3 (by decide) (by decide)
  have := p.mono 3 4 (by decide) (by decide)
  have := p.mono 4 7 (by decide) (by decide)
  have := p.mono 7 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 14 (by decide) (by decide)
  have := p.mono 14 16 (by decide) (by decide)
  simp [toll] at *
  omega

theorem Guarded.five4 (p : Guarded x 16 11 4) (total : x 0 + 30 ≤ x 16)
    (start : x 4 = x 0) : False := by
  have := p.two 10 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 9 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 8 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 6 5 1 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 4 2 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 3 7 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.two 4 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := p.one 11 (by decide)
  have := p.one 7 (by decide)
  have := p.one 6 (by decide)
  have := p.one 4 (by decide)
  have := p.mono 0 4 (by decide) (by decide)
  have := p.mono 4 6 (by decide) (by decide)
  have := p.mono 6 7 (by decide) (by decide)
  have := p.mono 7 8 (by decide) (by decide)
  have := p.mono 8 9 (by decide) (by decide)
  have := p.mono 9 10 (by decide) (by decide)
  have := p.mono 10 11 (by decide) (by decide)
  have := p.mono 11 12 (by decide) (by decide)
  have := p.mono 12 13 (by decide) (by decide)
  have := p.mono 13 16 (by decide) (by decide)
  simp [toll] at *
  omega

end SquareFold.Swing
