module

public import SquareFold.ArcScan

@[expose] public section
namespace SquareFold.Middle.ArcScan

def rowR (q b : ℤ) := allBetween (Scan.start 37 38 37 53 b) (min 38 (last 37 53 b))
  (Sparse.band (arcCut 27) q q 37 38 37 53 b)

theorem splitR (q : ℤ)
    (h19 : rowR q 19 = true)
    (h20 : rowR q 20 = true)
    (h21 : rowR q 21 = true)
    (h22 : rowR q 22 = true)
    (h23 : rowR q 23 = true)
    (h24 : rowR q 24 = true)
    (h25 : rowR q 25 = true)
    (h26 : rowR q 26 = true) :
    Sparse.segment (arcCut 27) 37 38 37 53 q q := by
  apply Sparse.one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,between_intro fun n low high => ?_⟩
  change rowR q n = true
  rcases (show n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26

theorem sliceR (q b c : ℤ)
    (l : allBetween (Scan.start 37 38 37 53 b) c
      (Sparse.band (arcCut 27) q q 37 38 37 53 b) = true)
    (r : allBetween (c+1) (min 38 (last 37 53 b))
      (Sparse.band (arcCut 27) q q 37 38 37 53 b) = true) : rowR q b = true := by
  apply between_intro
  intro a lo hi
  by_cases h : a ≤ c
  · exact between l lo h
  exact between r (by omega) hi

def rowL (q b : ℤ) := allBetween (Scan.start 37 37 38 53 b) (min 37 (last 38 53 b))
  (Sparse.band (arcCut 27) q q 37 37 38 53 b)

theorem splitL (q : ℤ)
    (h19 : rowL q 19 = true)
    (h20 : rowL q 20 = true)
    (h21 : rowL q 21 = true)
    (h22 : rowL q 22 = true)
    (h23 : rowL q 23 = true)
    (h24 : rowL q 24 = true)
    (h25 : rowL q 25 = true)
    (h26 : rowL q 26 = true) :
    Sparse.segment (arcCut 27) 37 37 38 53 q q := by
  apply Sparse.one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,between_intro fun n low high => ?_⟩
  change rowL q n = true
  rcases (show n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26

theorem sliceL (q b c : ℤ)
    (l : allBetween (Scan.start 37 37 38 53 b) c
      (Sparse.band (arcCut 27) q q 37 37 38 53 b) = true)
    (r : allBetween (c+1) (min 37 (last 38 53 b))
      (Sparse.band (arcCut 27) q q 37 37 38 53 b) = true) : rowL q b = true := by
  apply between_intro
  intro a lo hi
  by_cases h : a ≤ c
  · exact between l lo h
  exact between r (by omega) hi

end SquareFold.Middle.ArcScan
