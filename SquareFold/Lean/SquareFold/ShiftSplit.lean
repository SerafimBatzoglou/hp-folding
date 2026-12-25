module

public import SquareFold.ShiftScan

/-! Divide each large q row into small kernel reductions on Y counts. -/
@[expose] public section
namespace SquareFold.Middle.ShiftScan

def row12 (q b : ℤ) :=
  allBetween (Scan.start 47 48 47 67 b) (min 48 (last 47 67 b))
    (Sparse.band (offsetCuts 34) q q 47 48 47 67 b)

theorem split12 (q : ℤ)
    (h24 : row12 q 24 = true)
    (h25 : row12 q 25 = true)
    (h26 : row12 q 26 = true)
    (h27 : row12 q 27 = true)
    (h28 : row12 q 28 = true)
    (h29 : row12 q 29 = true)
    (h30 : row12 q 30 = true)
    (tail : allBetween 31 33 (row12 q) = true) :
    Sparse.segment (offsetCuts 34) 47 48 47 67 q q := by
  apply Sparse.one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,between_intro fun n low high => ?_⟩
  change row12 q n = true
  rcases (show n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ 31 ≤ n by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  exact between tail h (by omega)

theorem slice12 (q b c : ℤ)
    (l : allBetween (Scan.start 47 48 47 67 b) c
      (Sparse.band (offsetCuts 34) q q 47 48 47 67 b) = true)
    (r : allBetween (c+1) (min 48 (last 47 67 b))
      (Sparse.band (offsetCuts 34) q q 47 48 47 67 b) = true) : row12 q b = true := by
  apply between_intro
  intro a lo hi
  by_cases h : a ≤ c
  · exact between l lo h
  exact between r (by omega) hi

def rowL (q b : ℤ) :=
  allBetween (Scan.start 47 47 48 67 b) (min 47 (last 48 67 b))
    (Sparse.band (offsetCuts 34) q q 47 47 48 67 b)

theorem splitL (q : ℤ)
    (h24 : rowL q 24 = true)
    (h25 : rowL q 25 = true)
    (h26 : rowL q 26 = true)
    (h27 : rowL q 27 = true)
    (h28 : rowL q 28 = true)
    (h29 : rowL q 29 = true)
    (h30 : rowL q 30 = true)
    (tail : allBetween 31 33 (rowL q) = true) :
    Sparse.segment (offsetCuts 34) 47 47 48 67 q q := by
  apply Sparse.one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,between_intro fun n low high => ?_⟩
  change rowL q n = true
  rcases (show n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ 31 ≤ n by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  exact between tail h (by omega)

theorem sliceL (q b c : ℤ)
    (l : allBetween (Scan.start 47 47 48 67 b) c
      (Sparse.band (offsetCuts 34) q q 47 47 48 67 b) = true)
    (r : allBetween (c+1) (min 47 (last 48 67 b))
      (Sparse.band (offsetCuts 34) q q 47 47 48 67 b) = true) : rowL q b = true := by
  apply between_intro
  intro a lo hi
  by_cases h : a ≤ c
  · exact between l lo h
  exact between r (by omega) hi

end SquareFold.Middle.ShiftScan
