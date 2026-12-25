module

public import SquareFold.DozenScan
public import SquareFold.SparsePieces

@[expose] public section
namespace SquareFold.Middle.DozenScan

set_option Elab.async false
set_option maxHeartbeats 48000000

/- Enumerate the two unit counts before unfolding any charge. -/
theorem cellsL (q : ℤ)
    (h17_24 : Sparse.band (dozenCut 24) q q 33 33 33 47 17 24 = true)
    (h17_25 : Sparse.band (dozenCut 24) q q 33 33 33 47 17 25 = true)
    (h17_26 : Sparse.band (dozenCut 24) q q 33 33 33 47 17 26 = true)
    (h17_27 : Sparse.band (dozenCut 24) q q 33 33 33 47 17 27 = true)
    (h17_28 : Sparse.band (dozenCut 24) q q 33 33 33 47 17 28 = true)
    (h17_29 : Sparse.band (dozenCut 24) q q 33 33 33 47 17 29 = true)
    (h17_30 : Sparse.band (dozenCut 24) q q 33 33 33 47 17 30 = true)
    (h17_31 : Sparse.band (dozenCut 24) q q 33 33 33 47 17 31 = true)
    (h17_32 : Sparse.band (dozenCut 24) q q 33 33 33 47 17 32 = true)
    (h18_25 : Sparse.band (dozenCut 24) q q 33 33 33 47 18 25 = true)
    (h18_26 : Sparse.band (dozenCut 24) q q 33 33 33 47 18 26 = true)
    (h18_27 : Sparse.band (dozenCut 24) q q 33 33 33 47 18 27 = true)
    (h18_28 : Sparse.band (dozenCut 24) q q 33 33 33 47 18 28 = true)
    (h18_29 : Sparse.band (dozenCut 24) q q 33 33 33 47 18 29 = true)
    (h18_30 : Sparse.band (dozenCut 24) q q 33 33 33 47 18 30 = true)
    (h18_31 : Sparse.band (dozenCut 24) q q 33 33 33 47 18 31 = true)
    (h18_32 : Sparse.band (dozenCut 24) q q 33 33 33 47 18 32 = true)
    (h19_25 : Sparse.band (dozenCut 24) q q 33 33 33 47 19 25 = true)
    (h19_26 : Sparse.band (dozenCut 24) q q 33 33 33 47 19 26 = true)
    (h19_27 : Sparse.band (dozenCut 24) q q 33 33 33 47 19 27 = true)
    (h19_28 : Sparse.band (dozenCut 24) q q 33 33 33 47 19 28 = true)
    (h19_29 : Sparse.band (dozenCut 24) q q 33 33 33 47 19 29 = true)
    (h19_30 : Sparse.band (dozenCut 24) q q 33 33 33 47 19 30 = true)
    (h19_31 : Sparse.band (dozenCut 24) q q 33 33 33 47 19 31 = true)
    (h19_32 : Sparse.band (dozenCut 24) q q 33 33 33 47 19 32 = true)
    (h20_25 : Sparse.band (dozenCut 24) q q 33 33 33 47 20 25 = true)
    (h20_26 : Sparse.band (dozenCut 24) q q 33 33 33 47 20 26 = true)
    (h20_27 : Sparse.band (dozenCut 24) q q 33 33 33 47 20 27 = true)
    (h20_28 : Sparse.band (dozenCut 24) q q 33 33 33 47 20 28 = true)
    (h20_29 : Sparse.band (dozenCut 24) q q 33 33 33 47 20 29 = true)
    (h20_30 : Sparse.band (dozenCut 24) q q 33 33 33 47 20 30 = true)
    (h20_31 : Sparse.band (dozenCut 24) q q 33 33 33 47 20 31 = true)
    (h20_32 : Sparse.band (dozenCut 24) q q 33 33 33 47 20 32 = true)
    (h20_33 : Sparse.band (dozenCut 24) q q 33 33 33 47 20 33 = true)
    (h21_25 : Sparse.band (dozenCut 24) q q 33 33 33 47 21 25 = true)
    (h21_26 : Sparse.band (dozenCut 24) q q 33 33 33 47 21 26 = true)
    (h21_27 : Sparse.band (dozenCut 24) q q 33 33 33 47 21 27 = true)
    (h21_28 : Sparse.band (dozenCut 24) q q 33 33 33 47 21 28 = true)
    (h21_29 : Sparse.band (dozenCut 24) q q 33 33 33 47 21 29 = true)
    (h21_30 : Sparse.band (dozenCut 24) q q 33 33 33 47 21 30 = true)
    (h21_31 : Sparse.band (dozenCut 24) q q 33 33 33 47 21 31 = true)
    (h21_32 : Sparse.band (dozenCut 24) q q 33 33 33 47 21 32 = true)
    (h21_33 : Sparse.band (dozenCut 24) q q 33 33 33 47 21 33 = true)
    (h22_26 : Sparse.band (dozenCut 24) q q 33 33 33 47 22 26 = true)
    (h22_27 : Sparse.band (dozenCut 24) q q 33 33 33 47 22 27 = true)
    (h22_28 : Sparse.band (dozenCut 24) q q 33 33 33 47 22 28 = true)
    (h22_29 : Sparse.band (dozenCut 24) q q 33 33 33 47 22 29 = true)
    (h22_30 : Sparse.band (dozenCut 24) q q 33 33 33 47 22 30 = true)
    (h22_31 : Sparse.band (dozenCut 24) q q 33 33 33 47 22 31 = true)
    (h22_32 : Sparse.band (dozenCut 24) q q 33 33 33 47 22 32 = true)
    (h22_33 : Sparse.band (dozenCut 24) q q 33 33 33 47 22 33 = true)
    (h23_30 : Sparse.band (dozenCut 24) q q 33 33 33 47 23 30 = true)
    (h23_31 : Sparse.band (dozenCut 24) q q 33 33 33 47 23 31 = true)
    (h23_32 : Sparse.band (dozenCut 24) q q 33 33 33 47 23 32 = true)
    (h23_33 : Sparse.band (dozenCut 24) q q 33 33 33 47 23 33 = true) :
    Sparse.segment (dozenCut 24) 33 33 33 47 q q := by
  apply Sparse.one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,between_intro fun b lo hi => ?_⟩
  rcases (show b = 17 ∨ b = 18 ∨ b = 19 ∨ b = 20 ∨ b = 21 ∨ b = 22 ∨ b = 23 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply between_intro
    intro i l r
    have left : (24:ℤ) ≤ i := (show (24:ℤ) ≤ Scan.start 33 33 33 47 17 by decide).trans l
    have right : i ≤ (32:ℤ) := r.trans (show min (33:ℤ) (last 33 47 17) ≤ 32 by decide)
    rcases (show i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h17_24
    · exact h17_25
    · exact h17_26
    · exact h17_27
    · exact h17_28
    · exact h17_29
    · exact h17_30
    · exact h17_31
    · exact h17_32
  · apply between_intro
    intro i l r
    have left : (25:ℤ) ≤ i := (show (25:ℤ) ≤ Scan.start 33 33 33 47 18 by decide).trans l
    have right : i ≤ (32:ℤ) := r.trans (show min (33:ℤ) (last 33 47 18) ≤ 32 by decide)
    rcases (show i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h18_25
    · exact h18_26
    · exact h18_27
    · exact h18_28
    · exact h18_29
    · exact h18_30
    · exact h18_31
    · exact h18_32
  · apply between_intro
    intro i l r
    have left : (25:ℤ) ≤ i := (show (25:ℤ) ≤ Scan.start 33 33 33 47 19 by decide).trans l
    have right : i ≤ (32:ℤ) := r.trans (show min (33:ℤ) (last 33 47 19) ≤ 32 by decide)
    rcases (show i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h19_25
    · exact h19_26
    · exact h19_27
    · exact h19_28
    · exact h19_29
    · exact h19_30
    · exact h19_31
    · exact h19_32
  · apply between_intro
    intro i l r
    have left : (25:ℤ) ≤ i := (show (25:ℤ) ≤ Scan.start 33 33 33 47 20 by decide).trans l
    have right : i ≤ (33:ℤ) := r.trans (show min (33:ℤ) (last 33 47 20) ≤ 33 by decide)
    rcases (show i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h20_25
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
    have left : (25:ℤ) ≤ i := (show (25:ℤ) ≤ Scan.start 33 33 33 47 21 by decide).trans l
    have right : i ≤ (33:ℤ) := r.trans (show min (33:ℤ) (last 33 47 21) ≤ 33 by decide)
    rcases (show i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h21_25
    · exact h21_26
    · exact h21_27
    · exact h21_28
    · exact h21_29
    · exact h21_30
    · exact h21_31
    · exact h21_32
    · exact h21_33
  · apply between_intro
    intro i l r
    have left : (26:ℤ) ≤ i := (show (26:ℤ) ≤ Scan.start 33 33 33 47 22 by decide).trans l
    have right : i ≤ (33:ℤ) := r.trans (show min (33:ℤ) (last 33 47 22) ≤ 33 by decide)
    rcases (show i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h22_26
    · exact h22_27
    · exact h22_28
    · exact h22_29
    · exact h22_30
    · exact h22_31
    · exact h22_32
    · exact h22_33
  · apply between_intro
    intro i l r
    have left : (30:ℤ) ≤ i := (show (30:ℤ) ≤ Scan.start 33 33 33 47 23 by decide).trans l
    have right : i ≤ (33:ℤ) := r.trans (show min (33:ℤ) (last 33 47 23) ≤ 33 by decide)
    rcases (show i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 by omega) with
      rfl|rfl|rfl|rfl
    · exact h23_30
    · exact h23_31
    · exact h23_32
    · exact h23_33

end SquareFold.Middle.DozenScan
