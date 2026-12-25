module

public import SquareFold.TightTurnScan
public import SquareFold.SparsePieces

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem cellsL (q : ℤ)
    (h18_26 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 18 26 = true)
    (h18_27 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 18 27 = true)
    (h18_28 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 18 28 = true)
    (h18_29 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 18 29 = true)
    (h18_30 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 18 30 = true)
    (h18_31 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 18 31 = true)
    (h18_32 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 18 32 = true)
    (h19_26 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 19 26 = true)
    (h19_27 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 19 27 = true)
    (h19_28 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 19 28 = true)
    (h19_29 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 19 29 = true)
    (h19_30 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 19 30 = true)
    (h19_31 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 19 31 = true)
    (h19_32 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 19 32 = true)
    (h19_33 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 19 33 = true)
    (h20_26 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 20 26 = true)
    (h20_27 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 20 27 = true)
    (h20_28 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 20 28 = true)
    (h20_29 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 20 29 = true)
    (h20_30 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 20 30 = true)
    (h20_31 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 20 31 = true)
    (h20_32 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 20 32 = true)
    (h20_33 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 20 33 = true)
    (h21_27 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 21 27 = true)
    (h21_28 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 21 28 = true)
    (h21_29 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 21 29 = true)
    (h21_30 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 21 30 = true)
    (h21_31 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 21 31 = true)
    (h21_32 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 21 32 = true)
    (h21_33 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 21 33 = true)
    (h21_34 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 21 34 = true)
    (h22_28 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 22 28 = true)
    (h22_29 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 22 29 = true)
    (h22_30 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 22 30 = true)
    (h22_31 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 22 31 = true)
    (h22_32 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 22 32 = true)
    (h22_33 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 22 33 = true)
    (h22_34 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 22 34 = true)
    (h23_29 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 23 29 = true)
    (h23_30 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 23 30 = true)
    (h23_31 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 23 31 = true)
    (h23_32 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 23 32 = true)
    (h23_33 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 23 33 = true)
    (h23_34 : Sparse.band (tightTurnCut 25) q q 34 34 35 49 23 34 = true)
    : Sparse.segment (tightTurnCut 25) 34 34 35 49 q q := by
  apply Sparse.one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,between_intro fun b lo hi => ?_⟩
  rcases (show b = 18 ∨ b = 19 ∨ b = 20 ∨ b = 21 ∨ b = 22 ∨ b = 23 ∨ b = 24 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply between_intro
    intro i l r
    have left : (26:ℤ) ≤ i := (show (26:ℤ) ≤ Scan.start 34 34 35 49 18 by decide).trans l
    have right : i ≤ (32:ℤ) := r.trans (show min (34:ℤ) (last 35 49 18) ≤ 32 by decide)
    rcases (show i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h18_26
    · exact h18_27
    · exact h18_28
    · exact h18_29
    · exact h18_30
    · exact h18_31
    · exact h18_32
  · apply between_intro
    intro i l r
    have left : (26:ℤ) ≤ i := (show (26:ℤ) ≤ Scan.start 34 34 35 49 19 by decide).trans l
    have right : i ≤ (33:ℤ) := r.trans (show min (34:ℤ) (last 35 49 19) ≤ 33 by decide)
    rcases (show i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h19_26
    · exact h19_27
    · exact h19_28
    · exact h19_29
    · exact h19_30
    · exact h19_31
    · exact h19_32
    · exact h19_33
  · apply between_intro
    intro i l r
    have left : (26:ℤ) ≤ i := (show (26:ℤ) ≤ Scan.start 34 34 35 49 20 by decide).trans l
    have right : i ≤ (33:ℤ) := r.trans (show min (34:ℤ) (last 35 49 20) ≤ 33 by decide)
    rcases (show i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h20_26
    · exact h20_27
    · exact h20_28
    · exact h20_29
    · exact h20_30
    · exact h20_31
    · exact h20_32
    · exact h20_33
  · apply between_intro
    intro i l r
    have left : (27:ℤ) ≤ i := (show (27:ℤ) ≤ Scan.start 34 34 35 49 21 by decide).trans l
    have right : i ≤ (34:ℤ) := r.trans (show min (34:ℤ) (last 35 49 21) ≤ 34 by decide)
    rcases (show i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h21_27
    · exact h21_28
    · exact h21_29
    · exact h21_30
    · exact h21_31
    · exact h21_32
    · exact h21_33
    · exact h21_34
  · apply between_intro
    intro i l r
    have left : (28:ℤ) ≤ i := (show (28:ℤ) ≤ Scan.start 34 34 35 49 22 by decide).trans l
    have right : i ≤ (34:ℤ) := r.trans (show min (34:ℤ) (last 35 49 22) ≤ 34 by decide)
    rcases (show i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h22_28
    · exact h22_29
    · exact h22_30
    · exact h22_31
    · exact h22_32
    · exact h22_33
    · exact h22_34
  · apply between_intro
    intro i l r
    have left : (29:ℤ) ≤ i := (show (29:ℤ) ≤ Scan.start 34 34 35 49 23 by decide).trans l
    have right : i ≤ (34:ℤ) := r.trans (show min (34:ℤ) (last 35 49 23) ≤ 34 by decide)
    rcases (show i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact h23_29
    · exact h23_30
    · exact h23_31
    · exact h23_32
    · exact h23_33
    · exact h23_34
  · apply between_intro
    intro i l r
    have left : (38:ℤ) ≤ i := (show (38:ℤ) ≤ Scan.start 34 34 35 49 24 by decide).trans l
    have right : i ≤ (34:ℤ) := r.trans (show min (34:ℤ) (last 35 49 24) ≤ 34 by decide)
    omega

theorem cellsR (q : ℤ)
    (h17_26 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 17 26 = true)
    (h17_27 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 17 27 = true)
    (h17_28 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 17 28 = true)
    (h17_29 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 17 29 = true)
    (h17_30 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 17 30 = true)
    (h17_31 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 17 31 = true)
    (h17_32 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 17 32 = true)
    (h17_33 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 17 33 = true)
    (h17_34 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 17 34 = true)
    (h18_26 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 18 26 = true)
    (h18_27 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 18 27 = true)
    (h18_28 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 18 28 = true)
    (h18_29 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 18 29 = true)
    (h18_30 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 18 30 = true)
    (h18_31 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 18 31 = true)
    (h18_32 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 18 32 = true)
    (h18_33 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 18 33 = true)
    (h18_34 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 18 34 = true)
    (h19_26 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 19 26 = true)
    (h19_27 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 19 27 = true)
    (h19_28 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 19 28 = true)
    (h19_29 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 19 29 = true)
    (h19_30 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 19 30 = true)
    (h19_31 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 19 31 = true)
    (h19_32 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 19 32 = true)
    (h19_33 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 19 33 = true)
    (h19_34 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 19 34 = true)
    (h20_26 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 20 26 = true)
    (h20_27 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 20 27 = true)
    (h20_28 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 20 28 = true)
    (h20_29 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 20 29 = true)
    (h20_30 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 20 30 = true)
    (h20_31 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 20 31 = true)
    (h20_32 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 20 32 = true)
    (h20_33 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 20 33 = true)
    (h20_34 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 20 34 = true)
    (h21_27 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 21 27 = true)
    (h21_28 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 21 28 = true)
    (h21_29 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 21 29 = true)
    (h21_30 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 21 30 = true)
    (h21_31 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 21 31 = true)
    (h21_32 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 21 32 = true)
    (h21_33 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 21 33 = true)
    (h21_34 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 21 34 = true)
    (h21_35 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 21 35 = true)
    (h22_28 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 22 28 = true)
    (h22_29 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 22 29 = true)
    (h22_30 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 22 30 = true)
    (h22_31 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 22 31 = true)
    (h22_32 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 22 32 = true)
    (h22_33 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 22 33 = true)
    (h22_34 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 22 34 = true)
    (h22_35 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 22 35 = true)
    (h23_29 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 23 29 = true)
    (h23_30 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 23 30 = true)
    (h23_31 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 23 31 = true)
    (h23_32 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 23 32 = true)
    (h23_33 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 23 33 = true)
    (h23_34 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 23 34 = true)
    (h23_35 : Sparse.band (tightTurnCut 25) q q 34 35 34 49 23 35 = true)
    : Sparse.segment (tightTurnCut 25) 34 35 34 49 q q := by
  apply Sparse.one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,between_intro fun b lo hi => ?_⟩
  rcases (show b = 17 ∨ b = 18 ∨ b = 19 ∨ b = 20 ∨ b = 21 ∨ b = 22 ∨ b = 23 ∨ b = 24 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply between_intro
    intro i l r
    have left : (26:ℤ) ≤ i := (show (26:ℤ) ≤ Scan.start 34 35 34 49 17 by decide).trans l
    have right : i ≤ (34:ℤ) := r.trans (show min (35:ℤ) (last 34 49 17) ≤ 34 by decide)
    rcases (show i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h17_26
    · exact h17_27
    · exact h17_28
    · exact h17_29
    · exact h17_30
    · exact h17_31
    · exact h17_32
    · exact h17_33
    · exact h17_34
  · apply between_intro
    intro i l r
    have left : (26:ℤ) ≤ i := (show (26:ℤ) ≤ Scan.start 34 35 34 49 18 by decide).trans l
    have right : i ≤ (34:ℤ) := r.trans (show min (35:ℤ) (last 34 49 18) ≤ 34 by decide)
    rcases (show i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h18_26
    · exact h18_27
    · exact h18_28
    · exact h18_29
    · exact h18_30
    · exact h18_31
    · exact h18_32
    · exact h18_33
    · exact h18_34
  · apply between_intro
    intro i l r
    have left : (26:ℤ) ≤ i := (show (26:ℤ) ≤ Scan.start 34 35 34 49 19 by decide).trans l
    have right : i ≤ (34:ℤ) := r.trans (show min (35:ℤ) (last 34 49 19) ≤ 34 by decide)
    rcases (show i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h19_26
    · exact h19_27
    · exact h19_28
    · exact h19_29
    · exact h19_30
    · exact h19_31
    · exact h19_32
    · exact h19_33
    · exact h19_34
  · apply between_intro
    intro i l r
    have left : (26:ℤ) ≤ i := (show (26:ℤ) ≤ Scan.start 34 35 34 49 20 by decide).trans l
    have right : i ≤ (34:ℤ) := r.trans (show min (35:ℤ) (last 34 49 20) ≤ 34 by decide)
    rcases (show i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h20_26
    · exact h20_27
    · exact h20_28
    · exact h20_29
    · exact h20_30
    · exact h20_31
    · exact h20_32
    · exact h20_33
    · exact h20_34
  · apply between_intro
    intro i l r
    have left : (27:ℤ) ≤ i := (show (27:ℤ) ≤ Scan.start 34 35 34 49 21 by decide).trans l
    have right : i ≤ (35:ℤ) := r.trans (show min (35:ℤ) (last 34 49 21) ≤ 35 by decide)
    rcases (show i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h21_27
    · exact h21_28
    · exact h21_29
    · exact h21_30
    · exact h21_31
    · exact h21_32
    · exact h21_33
    · exact h21_34
    · exact h21_35
  · apply between_intro
    intro i l r
    have left : (28:ℤ) ≤ i := (show (28:ℤ) ≤ Scan.start 34 35 34 49 22 by decide).trans l
    have right : i ≤ (35:ℤ) := r.trans (show min (35:ℤ) (last 34 49 22) ≤ 35 by decide)
    rcases (show i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h22_28
    · exact h22_29
    · exact h22_30
    · exact h22_31
    · exact h22_32
    · exact h22_33
    · exact h22_34
    · exact h22_35
  · apply between_intro
    intro i l r
    have left : (29:ℤ) ≤ i := (show (29:ℤ) ≤ Scan.start 34 35 34 49 23 by decide).trans l
    have right : i ≤ (35:ℤ) := r.trans (show min (35:ℤ) (last 34 49 23) ≤ 35 by decide)
    rcases (show i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h23_29
    · exact h23_30
    · exact h23_31
    · exact h23_32
    · exact h23_33
    · exact h23_34
    · exact h23_35
  · apply between_intro
    intro i l r
    have left : (38:ℤ) ≤ i := (show (38:ℤ) ≤ Scan.start 34 35 34 49 24 by decide).trans l
    have right : i ≤ (35:ℤ) := r.trans (show min (35:ℤ) (last 34 49 24) ≤ 35 by decide)
    omega

end SquareFold.Middle.TightTurnScan
