module

public import SquareFold.LinkScan

/-! Divide each large q row into small kernel reductions on Y counts. -/
@[expose] public section
namespace SquareFold.Middle.LinkScan

def row4 (q b : ℤ) :=
  allBetween (Scan.start 36 36 36 51 b) (min 36 (last 36 51 b))
    (Sparse.band (linked 26) q q 36 36 36 51 b)

theorem split4 (q : ℤ)
    (h18 : row4 q 18 = true)
    (h19 : row4 q 19 = true)
    (h20 : row4 q 20 = true)
    (h21 : row4 q 21 = true)
    (h22 : row4 q 22 = true)
    (h23 : row4 q 23 = true)
    (h24 : row4 q 24 = true)
    (tail : allBetween 25 25 (row4 q) = true) :
    Sparse.segment (linked 26) 36 36 36 51 q q := by
  apply Sparse.one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,between_intro fun n low high => ?_⟩
  change row4 q n = true
  rcases (show n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ 25 ≤ n by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  exact between tail h (by omega)

end SquareFold.Middle.LinkScan
