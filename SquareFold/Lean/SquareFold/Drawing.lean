module

public import SquareFold.DrawingBasis
public import SquareFold.DrawingCut

/-! Public drawing interface for a request of size c. A common
witness for both insertion bounds follows from priced placements.
Identifying the returned algorithmic candidate remains separate. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

def HasPlacements (w : Word) (c : ℕ) : Prop :=
  let r := arms w c
  Drawing.Placed c (preferred r.1 r.2) r.1 r.2

theorem insertion_exists {w : Word} {c : ℕ} (h : HasPlacements w c) :
    ∃ f : Fold w, let r := arms w c
                  ∀ k, runPrice (preferred r.1 r.2) r.1 r.2 (score c f) k :=
  Drawing.common_fold c _ _ _ h

end SquareFold
