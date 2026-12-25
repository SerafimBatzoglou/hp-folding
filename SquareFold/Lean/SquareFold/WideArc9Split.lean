module

public import SquareFold.WideArcScan

@[expose] public section
namespace SquareFold.Middle.WideArcScan

def row (q b : ℤ) := allBetween (Scan.start 43 43 43 61 b) (min 43 (last 43 61 b))
  (Sparse.band (wideArcCut 31) q q 43 43 43 61 b)

theorem splitRow (q : ℤ)
    (h22 : row q 22 = true)
    (h23 : row q 23 = true)
    (h24 : row q 24 = true)
    (h25 : row q 25 = true)
    (h26 : row q 26 = true)
    (h27 : row q 27 = true)
    (h28 : row q 28 = true)
    (h29 : row q 29 = true)
    (h30 : row q 30 = true) :
    Sparse.segment (wideArcCut 31) 43 43 43 61 q q := by
  apply Sparse.one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,between_intro fun n low high => ?_⟩
  change row q n = true
  rcases (show n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30

theorem slice (q b : ℤ)
    (l : allBetween (Scan.start 43 43 43 61 b) 36
      (Sparse.band (wideArcCut 31) q q 43 43 43 61 b) = true)
    (m : allBetween 37 38
      (Sparse.band (wideArcCut 31) q q 43 43 43 61 b) = true)
    (n : allBetween 39 39
      (Sparse.band (wideArcCut 31) q q 43 43 43 61 b) = true)
    (r : allBetween 40 (min 43 (last 43 61 b))
      (Sparse.band (wideArcCut 31) q q 43 43 43 61 b) = true) : row q b = true := by
  apply between_intro
  intro a lo hi
  by_cases h : a ≤ 36
  · exact between l lo h
  by_cases k : a ≤ 38
  · exact between m (by omega) k
  by_cases j : a ≤ 39
  · exact between n (by omega) j
  exact between r (by omega) hi

end SquareFold.Middle.WideArcScan
