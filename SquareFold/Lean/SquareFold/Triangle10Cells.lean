module

public import SquareFold.TriangleScan
public import SquareFold.SparsePieces

@[expose] public section
namespace SquareFold.Middle.TriangleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

/- Enumerate the two unit counts before unfolding any charge. -/
theorem cellsL (q : ℤ)
    (h23_34 : Sparse.band (triangleCut 32) q q 44 44 45 63 23 34 = true)
    (h23_35 : Sparse.band (triangleCut 32) q q 44 44 45 63 23 35 = true)
    (h23_36 : Sparse.band (triangleCut 32) q q 44 44 45 63 23 36 = true)
    (h23_37 : Sparse.band (triangleCut 32) q q 44 44 45 63 23 37 = true)
    (h23_38 : Sparse.band (triangleCut 32) q q 44 44 45 63 23 38 = true)
    (h23_39 : Sparse.band (triangleCut 32) q q 44 44 45 63 23 39 = true)
    (h23_40 : Sparse.band (triangleCut 32) q q 44 44 45 63 23 40 = true)
    (h23_41 : Sparse.band (triangleCut 32) q q 44 44 45 63 23 41 = true)
    (h24_35 : Sparse.band (triangleCut 32) q q 44 44 45 63 24 35 = true)
    (h24_36 : Sparse.band (triangleCut 32) q q 44 44 45 63 24 36 = true)
    (h24_37 : Sparse.band (triangleCut 32) q q 44 44 45 63 24 37 = true)
    (h24_38 : Sparse.band (triangleCut 32) q q 44 44 45 63 24 38 = true)
    (h24_39 : Sparse.band (triangleCut 32) q q 44 44 45 63 24 39 = true)
    (h24_40 : Sparse.band (triangleCut 32) q q 44 44 45 63 24 40 = true)
    (h24_41 : Sparse.band (triangleCut 32) q q 44 44 45 63 24 41 = true)
    (h25_35 : Sparse.band (triangleCut 32) q q 44 44 45 63 25 35 = true)
    (h25_36 : Sparse.band (triangleCut 32) q q 44 44 45 63 25 36 = true)
    (h25_37 : Sparse.band (triangleCut 32) q q 44 44 45 63 25 37 = true)
    (h25_38 : Sparse.band (triangleCut 32) q q 44 44 45 63 25 38 = true)
    (h25_39 : Sparse.band (triangleCut 32) q q 44 44 45 63 25 39 = true)
    (h25_40 : Sparse.band (triangleCut 32) q q 44 44 45 63 25 40 = true)
    (h25_41 : Sparse.band (triangleCut 32) q q 44 44 45 63 25 41 = true)
    (h26_36 : Sparse.band (triangleCut 32) q q 44 44 45 63 26 36 = true)
    (h26_37 : Sparse.band (triangleCut 32) q q 44 44 45 63 26 37 = true)
    (h26_38 : Sparse.band (triangleCut 32) q q 44 44 45 63 26 38 = true)
    (h26_39 : Sparse.band (triangleCut 32) q q 44 44 45 63 26 39 = true)
    (h26_40 : Sparse.band (triangleCut 32) q q 44 44 45 63 26 40 = true)
    (h26_41 : Sparse.band (triangleCut 32) q q 44 44 45 63 26 41 = true)
    (h26_42 : Sparse.band (triangleCut 32) q q 44 44 45 63 26 42 = true)
    (h27_36 : Sparse.band (triangleCut 32) q q 44 44 45 63 27 36 = true)
    (h27_37 : Sparse.band (triangleCut 32) q q 44 44 45 63 27 37 = true)
    (h27_38 : Sparse.band (triangleCut 32) q q 44 44 45 63 27 38 = true)
    (h27_39 : Sparse.band (triangleCut 32) q q 44 44 45 63 27 39 = true)
    (h27_40 : Sparse.band (triangleCut 32) q q 44 44 45 63 27 40 = true)
    (h27_41 : Sparse.band (triangleCut 32) q q 44 44 45 63 27 41 = true)
    (h27_42 : Sparse.band (triangleCut 32) q q 44 44 45 63 27 42 = true)
    (h27_43 : Sparse.band (triangleCut 32) q q 44 44 45 63 27 43 = true)
    (h28_38 : Sparse.band (triangleCut 32) q q 44 44 45 63 28 38 = true)
    (h28_39 : Sparse.band (triangleCut 32) q q 44 44 45 63 28 39 = true)
    (h28_40 : Sparse.band (triangleCut 32) q q 44 44 45 63 28 40 = true)
    (h28_41 : Sparse.band (triangleCut 32) q q 44 44 45 63 28 41 = true)
    (h28_42 : Sparse.band (triangleCut 32) q q 44 44 45 63 28 42 = true)
    (h28_43 : Sparse.band (triangleCut 32) q q 44 44 45 63 28 43 = true)
    (h29_40 : Sparse.band (triangleCut 32) q q 44 44 45 63 29 40 = true)
    (h29_41 : Sparse.band (triangleCut 32) q q 44 44 45 63 29 41 = true)
    (h29_42 : Sparse.band (triangleCut 32) q q 44 44 45 63 29 42 = true)
    (h29_43 : Sparse.band (triangleCut 32) q q 44 44 45 63 29 43 = true)
    (h29_44 : Sparse.band (triangleCut 32) q q 44 44 45 63 29 44 = true) :
    Sparse.segment (triangleCut 32) 44 44 45 63 q q := by
  apply Sparse.one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,between_intro fun b lo hi => ?_⟩
  rcases (show b = 23 ∨ b = 24 ∨ b = 25 ∨ b = 26 ∨ b = 27 ∨ b = 28 ∨ b = 29 ∨ b = 30 ∨ b = 31 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply between_intro
    intro i l r
    have left : (34:ℤ) ≤ i := (show (34:ℤ) ≤ Scan.start 44 44 45 63 23 by decide).trans l
    have right : i ≤ (41:ℤ) := r.trans (show min (44:ℤ) (last 45 63 23) ≤ 41 by decide)
    rcases (show i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h23_34
    · exact h23_35
    · exact h23_36
    · exact h23_37
    · exact h23_38
    · exact h23_39
    · exact h23_40
    · exact h23_41
  · apply between_intro
    intro i l r
    have left : (35:ℤ) ≤ i := (show (35:ℤ) ≤ Scan.start 44 44 45 63 24 by decide).trans l
    have right : i ≤ (41:ℤ) := r.trans (show min (44:ℤ) (last 45 63 24) ≤ 41 by decide)
    rcases (show i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h24_35
    · exact h24_36
    · exact h24_37
    · exact h24_38
    · exact h24_39
    · exact h24_40
    · exact h24_41
  · apply between_intro
    intro i l r
    have left : (35:ℤ) ≤ i := (show (35:ℤ) ≤ Scan.start 44 44 45 63 25 by decide).trans l
    have right : i ≤ (41:ℤ) := r.trans (show min (44:ℤ) (last 45 63 25) ≤ 41 by decide)
    rcases (show i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h25_35
    · exact h25_36
    · exact h25_37
    · exact h25_38
    · exact h25_39
    · exact h25_40
    · exact h25_41
  · apply between_intro
    intro i l r
    have left : (36:ℤ) ≤ i := (show (36:ℤ) ≤ Scan.start 44 44 45 63 26 by decide).trans l
    have right : i ≤ (42:ℤ) := r.trans (show min (44:ℤ) (last 45 63 26) ≤ 42 by decide)
    rcases (show i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h26_36
    · exact h26_37
    · exact h26_38
    · exact h26_39
    · exact h26_40
    · exact h26_41
    · exact h26_42
  · apply between_intro
    intro i l r
    have left : (36:ℤ) ≤ i := (show (36:ℤ) ≤ Scan.start 44 44 45 63 27 by decide).trans l
    have right : i ≤ (43:ℤ) := r.trans (show min (44:ℤ) (last 45 63 27) ≤ 43 by decide)
    rcases (show i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h27_36
    · exact h27_37
    · exact h27_38
    · exact h27_39
    · exact h27_40
    · exact h27_41
    · exact h27_42
    · exact h27_43
  · apply between_intro
    intro i l r
    have left : (38:ℤ) ≤ i := (show (38:ℤ) ≤ Scan.start 44 44 45 63 28 by decide).trans l
    have right : i ≤ (43:ℤ) := r.trans (show min (44:ℤ) (last 45 63 28) ≤ 43 by decide)
    rcases (show i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact h28_38
    · exact h28_39
    · exact h28_40
    · exact h28_41
    · exact h28_42
    · exact h28_43
  · apply between_intro
    intro i l r
    have left : (40:ℤ) ≤ i := (show (40:ℤ) ≤ Scan.start 44 44 45 63 29 by decide).trans l
    have right : i ≤ (44:ℤ) := r.trans (show min (44:ℤ) (last 45 63 29) ≤ 44 by decide)
    rcases (show i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 by omega) with
      rfl|rfl|rfl|rfl|rfl
    · exact h29_40
    · exact h29_41
    · exact h29_42
    · exact h29_43
    · exact h29_44
  · rfl
  · rfl

theorem cellsR (q : ℤ)
    (h22_34 : Sparse.band (triangleCut 32) q q 44 45 44 63 22 34 = true)
    (h22_35 : Sparse.band (triangleCut 32) q q 44 45 44 63 22 35 = true)
    (h22_36 : Sparse.band (triangleCut 32) q q 44 45 44 63 22 36 = true)
    (h22_37 : Sparse.band (triangleCut 32) q q 44 45 44 63 22 37 = true)
    (h22_38 : Sparse.band (triangleCut 32) q q 44 45 44 63 22 38 = true)
    (h22_39 : Sparse.band (triangleCut 32) q q 44 45 44 63 22 39 = true)
    (h22_40 : Sparse.band (triangleCut 32) q q 44 45 44 63 22 40 = true)
    (h22_41 : Sparse.band (triangleCut 32) q q 44 45 44 63 22 41 = true)
    (h22_42 : Sparse.band (triangleCut 32) q q 44 45 44 63 22 42 = true)
    (h23_34 : Sparse.band (triangleCut 32) q q 44 45 44 63 23 34 = true)
    (h23_35 : Sparse.band (triangleCut 32) q q 44 45 44 63 23 35 = true)
    (h23_36 : Sparse.band (triangleCut 32) q q 44 45 44 63 23 36 = true)
    (h23_37 : Sparse.band (triangleCut 32) q q 44 45 44 63 23 37 = true)
    (h23_38 : Sparse.band (triangleCut 32) q q 44 45 44 63 23 38 = true)
    (h23_39 : Sparse.band (triangleCut 32) q q 44 45 44 63 23 39 = true)
    (h23_40 : Sparse.band (triangleCut 32) q q 44 45 44 63 23 40 = true)
    (h23_41 : Sparse.band (triangleCut 32) q q 44 45 44 63 23 41 = true)
    (h23_42 : Sparse.band (triangleCut 32) q q 44 45 44 63 23 42 = true)
    (h24_35 : Sparse.band (triangleCut 32) q q 44 45 44 63 24 35 = true)
    (h24_36 : Sparse.band (triangleCut 32) q q 44 45 44 63 24 36 = true)
    (h24_37 : Sparse.band (triangleCut 32) q q 44 45 44 63 24 37 = true)
    (h24_38 : Sparse.band (triangleCut 32) q q 44 45 44 63 24 38 = true)
    (h24_39 : Sparse.band (triangleCut 32) q q 44 45 44 63 24 39 = true)
    (h24_40 : Sparse.band (triangleCut 32) q q 44 45 44 63 24 40 = true)
    (h24_41 : Sparse.band (triangleCut 32) q q 44 45 44 63 24 41 = true)
    (h24_42 : Sparse.band (triangleCut 32) q q 44 45 44 63 24 42 = true)
    (h25_35 : Sparse.band (triangleCut 32) q q 44 45 44 63 25 35 = true)
    (h25_36 : Sparse.band (triangleCut 32) q q 44 45 44 63 25 36 = true)
    (h25_37 : Sparse.band (triangleCut 32) q q 44 45 44 63 25 37 = true)
    (h25_38 : Sparse.band (triangleCut 32) q q 44 45 44 63 25 38 = true)
    (h25_39 : Sparse.band (triangleCut 32) q q 44 45 44 63 25 39 = true)
    (h25_40 : Sparse.band (triangleCut 32) q q 44 45 44 63 25 40 = true)
    (h25_41 : Sparse.band (triangleCut 32) q q 44 45 44 63 25 41 = true)
    (h25_42 : Sparse.band (triangleCut 32) q q 44 45 44 63 25 42 = true)
    (h25_43 : Sparse.band (triangleCut 32) q q 44 45 44 63 25 43 = true)
    (h26_36 : Sparse.band (triangleCut 32) q q 44 45 44 63 26 36 = true)
    (h26_37 : Sparse.band (triangleCut 32) q q 44 45 44 63 26 37 = true)
    (h26_38 : Sparse.band (triangleCut 32) q q 44 45 44 63 26 38 = true)
    (h26_39 : Sparse.band (triangleCut 32) q q 44 45 44 63 26 39 = true)
    (h26_40 : Sparse.band (triangleCut 32) q q 44 45 44 63 26 40 = true)
    (h26_41 : Sparse.band (triangleCut 32) q q 44 45 44 63 26 41 = true)
    (h26_42 : Sparse.band (triangleCut 32) q q 44 45 44 63 26 42 = true)
    (h26_43 : Sparse.band (triangleCut 32) q q 44 45 44 63 26 43 = true)
    (h27_36 : Sparse.band (triangleCut 32) q q 44 45 44 63 27 36 = true)
    (h27_37 : Sparse.band (triangleCut 32) q q 44 45 44 63 27 37 = true)
    (h27_38 : Sparse.band (triangleCut 32) q q 44 45 44 63 27 38 = true)
    (h27_39 : Sparse.band (triangleCut 32) q q 44 45 44 63 27 39 = true)
    (h27_40 : Sparse.band (triangleCut 32) q q 44 45 44 63 27 40 = true)
    (h27_41 : Sparse.band (triangleCut 32) q q 44 45 44 63 27 41 = true)
    (h27_42 : Sparse.band (triangleCut 32) q q 44 45 44 63 27 42 = true)
    (h27_43 : Sparse.band (triangleCut 32) q q 44 45 44 63 27 43 = true)
    (h27_44 : Sparse.band (triangleCut 32) q q 44 45 44 63 27 44 = true)
    (h28_38 : Sparse.band (triangleCut 32) q q 44 45 44 63 28 38 = true)
    (h28_39 : Sparse.band (triangleCut 32) q q 44 45 44 63 28 39 = true)
    (h28_40 : Sparse.band (triangleCut 32) q q 44 45 44 63 28 40 = true)
    (h28_41 : Sparse.band (triangleCut 32) q q 44 45 44 63 28 41 = true)
    (h28_42 : Sparse.band (triangleCut 32) q q 44 45 44 63 28 42 = true)
    (h28_43 : Sparse.band (triangleCut 32) q q 44 45 44 63 28 43 = true)
    (h28_44 : Sparse.band (triangleCut 32) q q 44 45 44 63 28 44 = true)
    (h29_40 : Sparse.band (triangleCut 32) q q 44 45 44 63 29 40 = true)
    (h29_41 : Sparse.band (triangleCut 32) q q 44 45 44 63 29 41 = true)
    (h29_42 : Sparse.band (triangleCut 32) q q 44 45 44 63 29 42 = true)
    (h29_43 : Sparse.band (triangleCut 32) q q 44 45 44 63 29 43 = true)
    (h29_44 : Sparse.band (triangleCut 32) q q 44 45 44 63 29 44 = true)
    (h29_45 : Sparse.band (triangleCut 32) q q 44 45 44 63 29 45 = true)
    (h30_45 : Sparse.band (triangleCut 32) q q 44 45 44 63 30 45 = true) :
    Sparse.segment (triangleCut 32) 44 45 44 63 q q := by
  apply Sparse.one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,between_intro fun b lo hi => ?_⟩
  rcases (show b = 22 ∨ b = 23 ∨ b = 24 ∨ b = 25 ∨ b = 26 ∨ b = 27 ∨ b = 28 ∨ b = 29 ∨ b = 30 ∨ b = 31 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply between_intro
    intro i l r
    have left : (34:ℤ) ≤ i := (show (34:ℤ) ≤ Scan.start 44 45 44 63 22 by decide).trans l
    have right : i ≤ (42:ℤ) := r.trans (show min (45:ℤ) (last 44 63 22) ≤ 42 by decide)
    rcases (show i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h22_34
    · exact h22_35
    · exact h22_36
    · exact h22_37
    · exact h22_38
    · exact h22_39
    · exact h22_40
    · exact h22_41
    · exact h22_42
  · apply between_intro
    intro i l r
    have left : (34:ℤ) ≤ i := (show (34:ℤ) ≤ Scan.start 44 45 44 63 23 by decide).trans l
    have right : i ≤ (42:ℤ) := r.trans (show min (45:ℤ) (last 44 63 23) ≤ 42 by decide)
    rcases (show i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h23_34
    · exact h23_35
    · exact h23_36
    · exact h23_37
    · exact h23_38
    · exact h23_39
    · exact h23_40
    · exact h23_41
    · exact h23_42
  · apply between_intro
    intro i l r
    have left : (35:ℤ) ≤ i := (show (35:ℤ) ≤ Scan.start 44 45 44 63 24 by decide).trans l
    have right : i ≤ (42:ℤ) := r.trans (show min (45:ℤ) (last 44 63 24) ≤ 42 by decide)
    rcases (show i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h24_35
    · exact h24_36
    · exact h24_37
    · exact h24_38
    · exact h24_39
    · exact h24_40
    · exact h24_41
    · exact h24_42
  · apply between_intro
    intro i l r
    have left : (35:ℤ) ≤ i := (show (35:ℤ) ≤ Scan.start 44 45 44 63 25 by decide).trans l
    have right : i ≤ (43:ℤ) := r.trans (show min (45:ℤ) (last 44 63 25) ≤ 43 by decide)
    rcases (show i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h25_35
    · exact h25_36
    · exact h25_37
    · exact h25_38
    · exact h25_39
    · exact h25_40
    · exact h25_41
    · exact h25_42
    · exact h25_43
  · apply between_intro
    intro i l r
    have left : (36:ℤ) ≤ i := (show (36:ℤ) ≤ Scan.start 44 45 44 63 26 by decide).trans l
    have right : i ≤ (43:ℤ) := r.trans (show min (45:ℤ) (last 44 63 26) ≤ 43 by decide)
    rcases (show i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h26_36
    · exact h26_37
    · exact h26_38
    · exact h26_39
    · exact h26_40
    · exact h26_41
    · exact h26_42
    · exact h26_43
  · apply between_intro
    intro i l r
    have left : (36:ℤ) ≤ i := (show (36:ℤ) ≤ Scan.start 44 45 44 63 27 by decide).trans l
    have right : i ≤ (44:ℤ) := r.trans (show min (45:ℤ) (last 44 63 27) ≤ 44 by decide)
    rcases (show i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h27_36
    · exact h27_37
    · exact h27_38
    · exact h27_39
    · exact h27_40
    · exact h27_41
    · exact h27_42
    · exact h27_43
    · exact h27_44
  · apply between_intro
    intro i l r
    have left : (38:ℤ) ≤ i := (show (38:ℤ) ≤ Scan.start 44 45 44 63 28 by decide).trans l
    have right : i ≤ (44:ℤ) := r.trans (show min (45:ℤ) (last 44 63 28) ≤ 44 by decide)
    rcases (show i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h28_38
    · exact h28_39
    · exact h28_40
    · exact h28_41
    · exact h28_42
    · exact h28_43
    · exact h28_44
  · apply between_intro
    intro i l r
    have left : (40:ℤ) ≤ i := (show (40:ℤ) ≤ Scan.start 44 45 44 63 29 by decide).trans l
    have right : i ≤ (45:ℤ) := r.trans (show min (45:ℤ) (last 44 63 29) ≤ 45 by decide)
    rcases (show i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact h29_40
    · exact h29_41
    · exact h29_42
    · exact h29_43
    · exact h29_44
    · exact h29_45
  · apply between_intro
    intro i l r
    have left : (45:ℤ) ≤ i := (show (45:ℤ) ≤ Scan.start 44 45 44 63 30 by decide).trans l
    have right : i ≤ (45:ℤ) := r.trans (show min (45:ℤ) (last 44 63 30) ≤ 45 by decide)
    rcases (show i = 45 by omega) with
      rfl
    · exact h30_45
  · rfl

end SquareFold.Middle.TriangleScan
