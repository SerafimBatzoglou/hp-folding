module

public import SquareFold.SingleScan

@[expose] public section
namespace SquareFold.Middle.SingleScan

def rowR (q b : ℤ) :=
  allBetween (Scan.start 30 31 30 43 b) (min 31 (last 30 43 b))
    (Sparse.band (singleCut 22) q q 30 31 30 43 b)

theorem splitR (q : ℤ)
    (h15 : rowR q 15 = true)
    (h16 : rowR q 16 = true)
    (h17 : rowR q 17 = true)
    (h18 : rowR q 18 = true)
    (h19 : rowR q 19 = true)
    (h20 : rowR q 20 = true)
    (h21 : rowR q 21 = true) :
    Sparse.segment (singleCut 22) 30 31 30 43 q q := by
  apply Sparse.one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,between_intro fun n low high => ?_⟩
  change rowR q n = true
  rcases (show n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21

theorem sliceR (q b c : ℤ)
    (l : allBetween (Scan.start 30 31 30 43 b) c
      (Sparse.band (singleCut 22) q q 30 31 30 43 b) = true)
    (r : allBetween (c+1) (min 31 (last 30 43 b))
      (Sparse.band (singleCut 22) q q 30 31 30 43 b) = true) : rowR q b = true := by
  apply between_intro
  intro a lo hi
  by_cases h : a ≤ c
  · exact between l lo h
  exact between r (by omega) hi

def rowL (q b : ℤ) :=
  allBetween (Scan.start 30 30 31 43 b) (min 30 (last 31 43 b))
    (Sparse.band (singleCut 22) q q 30 30 31 43 b)

theorem splitL (q : ℤ)
    (h16 : rowL q 16 = true)
    (h17 : rowL q 17 = true)
    (h18 : rowL q 18 = true)
    (h19 : rowL q 19 = true)
    (h20 : rowL q 20 = true)
    (h21 : rowL q 21 = true) :
    Sparse.segment (singleCut 22) 30 30 31 43 q q := by
  apply Sparse.one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,between_intro fun n low high => ?_⟩
  change rowL q n = true
  rcases (show n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21

theorem sliceL (q b c : ℤ)
    (l : allBetween (Scan.start 30 30 31 43 b) c
      (Sparse.band (singleCut 22) q q 30 30 31 43 b) = true)
    (r : allBetween (c+1) (min 30 (last 31 43 b))
      (Sparse.band (singleCut 22) q q 30 30 31 43 b) = true) : rowL q b = true := by
  apply between_intro
  intro a lo hi
  by_cases h : a ≤ c
  · exact between l lo h
  exact between r (by omega) hi

end SquareFold.Middle.SingleScan
