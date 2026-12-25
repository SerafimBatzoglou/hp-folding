module

public import SquareHP.GuardTable

/-! Simultaneous vertical adjacencies for the same assignment,
    including the innermost H's on both sides. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open Draw
variable {s : Size} {B : s.Program} {E : Finset ℕ} {v : Positions} {R : Regions}

theorem MiddleRows.columns (m : B.MiddleRows E v R)
    (w : ∀ k ∈ E, s.InBody 10 k) : s.Columns E (B.extendTable v) := by
  refine ⟨w,?_,?_,?_⟩
  · intro a b t h
    have l : a ≤ s.baseLink := by have := s.guard_ranks t; omega
    rw [(m.section_at t h.le).west_guard l,(m.section_at (t+1) h).west_guard l]
    apply neighbor
    dsimp
    omega
  · intro a b t h
    rw [(m.section_at t h.le).from_east b,(m.section_at (t+1) h).from_east b]
    apply neighbor
    dsimp
    omega
  intro l h k b e t i j
  have x := body_between h i j.le b
  have y := body_between h (show l ≤ t+1 by omega) j b
  rw [B.keep_middle v x.1 x.2,B.keep_middle v y.1 y.2]
  exact m.body l h k b e t i j

end SquareHP.Rails.Size.Program
