module

public import SquareFold.WideArc9Q11

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q12_22a : allBetween (Scan.start 43 43 43 61 22) 36
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 22) = true := by decide +kernel

private theorem q12_22b : allBetween 37 37
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 22) = true := by decide +kernel

private theorem q12_22c : allBetween 38 38
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 22) = true := by decide +kernel

private theorem q12_22d : allBetween 39 39
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 22) = true := by decide +kernel

private theorem q12_22e : allBetween 40 (min 43 (last 43 61 22))
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 22) = true := by decide +kernel

private theorem q12_22 : row 12 22 = true := by
  refine slice 12 22 q12_22a ?_ q12_22d q12_22e
  apply between_intro
  intro i l r
  rcases (show i = 37 ∨ i = 38 by omega) with rfl|rfl
  · exact between q12_22b le_rfl le_rfl
  exact between q12_22c le_rfl le_rfl

private theorem q12_23a : allBetween (Scan.start 43 43 43 61 23) 36
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 23) = true := by decide +kernel

private theorem q12_23b : allBetween 37 37
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 23) = true := by decide +kernel

private theorem q12_23c : allBetween 38 38
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 23) = true := by decide +kernel

private theorem q12_23d : allBetween 39 39
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 23) = true := by decide +kernel

private theorem q12_23e : allBetween 40 (min 43 (last 43 61 23))
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 23) = true := by decide +kernel

private theorem q12_23 : row 12 23 = true := by
  refine slice 12 23 q12_23a ?_ q12_23d q12_23e
  apply between_intro
  intro i l r
  rcases (show i = 37 ∨ i = 38 by omega) with rfl|rfl
  · exact between q12_23b le_rfl le_rfl
  exact between q12_23c le_rfl le_rfl

private theorem q12_24a : allBetween (Scan.start 43 43 43 61 24) 36
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 24) = true := by decide +kernel

private theorem q12_24b : allBetween 37 37
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 24) = true := by decide +kernel

private theorem q12_24c : allBetween 38 38
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 24) = true := by decide +kernel

private theorem q12_24d : allBetween 39 39
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 24) = true := by decide +kernel

private theorem q12_24e : allBetween 40 (min 43 (last 43 61 24))
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 24) = true := by decide +kernel

private theorem q12_24 : row 12 24 = true := by
  refine slice 12 24 q12_24a ?_ q12_24d q12_24e
  apply between_intro
  intro i l r
  rcases (show i = 37 ∨ i = 38 by omega) with rfl|rfl
  · exact between q12_24b le_rfl le_rfl
  exact between q12_24c le_rfl le_rfl

private theorem q12_25a : allBetween (Scan.start 43 43 43 61 25) 36
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 25) = true := by decide +kernel

private theorem q12_25b : allBetween 37 37
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 25) = true := by decide +kernel

private theorem q12_25c : allBetween 38 38
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 25) = true := by decide +kernel

private theorem q12_25d : allBetween 39 39
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 25) = true := by decide +kernel

private theorem q12_25e : allBetween 40 (min 43 (last 43 61 25))
    (Sparse.band (wideArcCut 31) 12 12 43 43 43 61 25) = true := by decide +kernel

private theorem q12_25 : row 12 25 = true := by
  refine slice 12 25 q12_25a ?_ q12_25d q12_25e
  apply between_intro
  intro i l r
  rcases (show i = 37 ∨ i = 38 by omega) with rfl|rfl
  · exact between q12_25b le_rfl le_rfl
  exact between q12_25c le_rfl le_rfl

private theorem q12_26 : row 12 26 = true := by decide +kernel

private theorem q12_27 : row 12 27 = true := by decide +kernel

private theorem q12_28 : row 12 28 = true := by decide +kernel

private theorem q12_29 : row 12 29 = true := by decide +kernel

private theorem q12_30 : row 12 30 = true := by decide +kernel

theorem q12 : Sparse.segment (wideArcCut 31) 43 43 43 61 12 12 := by
  exact splitRow 12 q12_22 q12_23 q12_24 q12_25 q12_26 q12_27 q12_28 q12_29 q12_30

end SquareFold.Middle.WideArcScan
