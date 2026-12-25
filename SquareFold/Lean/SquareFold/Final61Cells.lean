module

public import SquareFold.DirectSegment
public import SquareFold.FinalScan

@[expose] public section
namespace SquareFold.Middle.FinalScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem cellsL (l r : ℤ)
    (h15_21 : Sparse.band (finalCut 22) l r 30 30 30 43 15 21 = true)
    (h15_22 : Sparse.band (finalCut 22) l r 30 30 30 43 15 22 = true)
    (h15_23 : Sparse.band (finalCut 22) l r 30 30 30 43 15 23 = true)
    (h15_24 : Sparse.band (finalCut 22) l r 30 30 30 43 15 24 = true)
    (h15_25 : Sparse.band (finalCut 22) l r 30 30 30 43 15 25 = true)
    (h15_26 : Sparse.band (finalCut 22) l r 30 30 30 43 15 26 = true)
    (h15_27 : Sparse.band (finalCut 22) l r 30 30 30 43 15 27 = true)
    (h15_28 : Sparse.band (finalCut 22) l r 30 30 30 43 15 28 = true)
    (h15_29 : Sparse.band (finalCut 22) l r 30 30 30 43 15 29 = true)
    (h15_30 : Sparse.band (finalCut 22) l r 30 30 30 43 15 30 = true)
    (h16_21 : Sparse.band (finalCut 22) l r 30 30 30 43 16 21 = true)
    (h16_22 : Sparse.band (finalCut 22) l r 30 30 30 43 16 22 = true)
    (h16_23 : Sparse.band (finalCut 22) l r 30 30 30 43 16 23 = true)
    (h16_24 : Sparse.band (finalCut 22) l r 30 30 30 43 16 24 = true)
    (h16_25 : Sparse.band (finalCut 22) l r 30 30 30 43 16 25 = true)
    (h16_26 : Sparse.band (finalCut 22) l r 30 30 30 43 16 26 = true)
    (h16_27 : Sparse.band (finalCut 22) l r 30 30 30 43 16 27 = true)
    (h16_28 : Sparse.band (finalCut 22) l r 30 30 30 43 16 28 = true)
    (h16_29 : Sparse.band (finalCut 22) l r 30 30 30 43 16 29 = true)
    (h16_30 : Sparse.band (finalCut 22) l r 30 30 30 43 16 30 = true)
    (h17_21 : Sparse.band (finalCut 22) l r 30 30 30 43 17 21 = true)
    (h17_22 : Sparse.band (finalCut 22) l r 30 30 30 43 17 22 = true)
    (h17_23 : Sparse.band (finalCut 22) l r 30 30 30 43 17 23 = true)
    (h17_24 : Sparse.band (finalCut 22) l r 30 30 30 43 17 24 = true)
    (h17_25 : Sparse.band (finalCut 22) l r 30 30 30 43 17 25 = true)
    (h17_26 : Sparse.band (finalCut 22) l r 30 30 30 43 17 26 = true)
    (h17_27 : Sparse.band (finalCut 22) l r 30 30 30 43 17 27 = true)
    (h17_28 : Sparse.band (finalCut 22) l r 30 30 30 43 17 28 = true)
    (h17_29 : Sparse.band (finalCut 22) l r 30 30 30 43 17 29 = true)
    (h17_30 : Sparse.band (finalCut 22) l r 30 30 30 43 17 30 = true)
    (h18_21 : Sparse.band (finalCut 22) l r 30 30 30 43 18 21 = true)
    (h18_22 : Sparse.band (finalCut 22) l r 30 30 30 43 18 22 = true)
    (h18_23 : Sparse.band (finalCut 22) l r 30 30 30 43 18 23 = true)
    (h18_24 : Sparse.band (finalCut 22) l r 30 30 30 43 18 24 = true)
    (h18_25 : Sparse.band (finalCut 22) l r 30 30 30 43 18 25 = true)
    (h18_26 : Sparse.band (finalCut 22) l r 30 30 30 43 18 26 = true)
    (h18_27 : Sparse.band (finalCut 22) l r 30 30 30 43 18 27 = true)
    (h18_28 : Sparse.band (finalCut 22) l r 30 30 30 43 18 28 = true)
    (h18_29 : Sparse.band (finalCut 22) l r 30 30 30 43 18 29 = true)
    (h18_30 : Sparse.band (finalCut 22) l r 30 30 30 43 18 30 = true)
    (h19_20 : Sparse.band (finalCut 22) l r 30 30 30 43 19 20 = true)
    (h19_21 : Sparse.band (finalCut 22) l r 30 30 30 43 19 21 = true)
    (h19_22 : Sparse.band (finalCut 22) l r 30 30 30 43 19 22 = true)
    (h19_23 : Sparse.band (finalCut 22) l r 30 30 30 43 19 23 = true)
    (h19_24 : Sparse.band (finalCut 22) l r 30 30 30 43 19 24 = true)
    (h19_25 : Sparse.band (finalCut 22) l r 30 30 30 43 19 25 = true)
    (h19_26 : Sparse.band (finalCut 22) l r 30 30 30 43 19 26 = true)
    (h19_27 : Sparse.band (finalCut 22) l r 30 30 30 43 19 27 = true)
    (h19_28 : Sparse.band (finalCut 22) l r 30 30 30 43 19 28 = true)
    (h19_29 : Sparse.band (finalCut 22) l r 30 30 30 43 19 29 = true)
    (h19_30 : Sparse.band (finalCut 22) l r 30 30 30 43 19 30 = true)
    (h20_21 : Sparse.band (finalCut 22) l r 30 30 30 43 20 21 = true)
    (h20_22 : Sparse.band (finalCut 22) l r 30 30 30 43 20 22 = true)
    (h20_23 : Sparse.band (finalCut 22) l r 30 30 30 43 20 23 = true)
    (h20_24 : Sparse.band (finalCut 22) l r 30 30 30 43 20 24 = true)
    (h20_25 : Sparse.band (finalCut 22) l r 30 30 30 43 20 25 = true)
    (h20_26 : Sparse.band (finalCut 22) l r 30 30 30 43 20 26 = true)
    (h20_27 : Sparse.band (finalCut 22) l r 30 30 30 43 20 27 = true)
    (h20_28 : Sparse.band (finalCut 22) l r 30 30 30 43 20 28 = true)
    (h20_29 : Sparse.band (finalCut 22) l r 30 30 30 43 20 29 = true)
    (h20_30 : Sparse.band (finalCut 22) l r 30 30 30 43 20 30 = true)
    (h21_22 : Sparse.band (finalCut 22) l r 30 30 30 43 21 22 = true)
    (h21_23 : Sparse.band (finalCut 22) l r 30 30 30 43 21 23 = true)
    (h21_24 : Sparse.band (finalCut 22) l r 30 30 30 43 21 24 = true)
    (h21_25 : Sparse.band (finalCut 22) l r 30 30 30 43 21 25 = true)
    (h21_26 : Sparse.band (finalCut 22) l r 30 30 30 43 21 26 = true)
    (h21_27 : Sparse.band (finalCut 22) l r 30 30 30 43 21 27 = true)
    (h21_28 : Sparse.band (finalCut 22) l r 30 30 30 43 21 28 = true)
    (h21_29 : Sparse.band (finalCut 22) l r 30 30 30 43 21 29 = true)
    (h21_30 : Sparse.band (finalCut 22) l r 30 30 30 43 21 30 = true) :
    Direct.segment (finalCut 22) 30 30 30 22 l r := by
  apply Direct.one
  unfold Direct.inside
  dsimp only
  refine Bool.and_eq_true_iff.mpr ⟨by decide,between_intro ?_⟩
  intro b lo hi
  change (15:ℤ) ≤ b at lo
  change b ≤ (21:ℤ) at hi
  rcases (show b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 ∨ b = 19 ∨ b = 20 ∨ b = 21 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply between_intro
    intro a ha hb
    have lower : (21:ℤ) ≤ a :=
      (show (21:ℤ) ≤ max (15+1) (Scan.start 30 30 30 43 15) by decide).trans ha
    have upper : a ≤ (30:ℤ) :=
      hb.trans (show min (30:ℤ) (last 30 43 15) ≤ 30 by decide)
    rcases (show a = 21 ∨ a = 22 ∨ a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h15_21
    · exact h15_22
    · exact h15_23
    · exact h15_24
    · exact h15_25
    · exact h15_26
    · exact h15_27
    · exact h15_28
    · exact h15_29
    · exact h15_30
  · apply between_intro
    intro a ha hb
    have lower : (21:ℤ) ≤ a :=
      (show (21:ℤ) ≤ max (16+1) (Scan.start 30 30 30 43 16) by decide).trans ha
    have upper : a ≤ (30:ℤ) :=
      hb.trans (show min (30:ℤ) (last 30 43 16) ≤ 30 by decide)
    rcases (show a = 21 ∨ a = 22 ∨ a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h16_21
    · exact h16_22
    · exact h16_23
    · exact h16_24
    · exact h16_25
    · exact h16_26
    · exact h16_27
    · exact h16_28
    · exact h16_29
    · exact h16_30
  · apply between_intro
    intro a ha hb
    have lower : (21:ℤ) ≤ a :=
      (show (21:ℤ) ≤ max (17+1) (Scan.start 30 30 30 43 17) by decide).trans ha
    have upper : a ≤ (30:ℤ) :=
      hb.trans (show min (30:ℤ) (last 30 43 17) ≤ 30 by decide)
    rcases (show a = 21 ∨ a = 22 ∨ a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h17_21
    · exact h17_22
    · exact h17_23
    · exact h17_24
    · exact h17_25
    · exact h17_26
    · exact h17_27
    · exact h17_28
    · exact h17_29
    · exact h17_30
  · apply between_intro
    intro a ha hb
    have lower : (21:ℤ) ≤ a :=
      (show (21:ℤ) ≤ max (18+1) (Scan.start 30 30 30 43 18) by decide).trans ha
    have upper : a ≤ (30:ℤ) :=
      hb.trans (show min (30:ℤ) (last 30 43 18) ≤ 30 by decide)
    rcases (show a = 21 ∨ a = 22 ∨ a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h18_21
    · exact h18_22
    · exact h18_23
    · exact h18_24
    · exact h18_25
    · exact h18_26
    · exact h18_27
    · exact h18_28
    · exact h18_29
    · exact h18_30
  · apply between_intro
    intro a ha hb
    have lower : (20:ℤ) ≤ a :=
      (show (20:ℤ) ≤ max (19+1) (Scan.start 30 30 30 43 19) by decide).trans ha
    have upper : a ≤ (30:ℤ) :=
      hb.trans (show min (30:ℤ) (last 30 43 19) ≤ 30 by decide)
    rcases (show a = 20 ∨ a = 21 ∨ a = 22 ∨ a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h19_20
    · exact h19_21
    · exact h19_22
    · exact h19_23
    · exact h19_24
    · exact h19_25
    · exact h19_26
    · exact h19_27
    · exact h19_28
    · exact h19_29
    · exact h19_30
  · apply between_intro
    intro a ha hb
    have lower : (21:ℤ) ≤ a :=
      (show (21:ℤ) ≤ max (20+1) (Scan.start 30 30 30 43 20) by decide).trans ha
    have upper : a ≤ (30:ℤ) :=
      hb.trans (show min (30:ℤ) (last 30 43 20) ≤ 30 by decide)
    rcases (show a = 21 ∨ a = 22 ∨ a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h20_21
    · exact h20_22
    · exact h20_23
    · exact h20_24
    · exact h20_25
    · exact h20_26
    · exact h20_27
    · exact h20_28
    · exact h20_29
    · exact h20_30
  · apply between_intro
    intro a ha hb
    have lower : (22:ℤ) ≤ a :=
      (show (22:ℤ) ≤ max (21+1) (Scan.start 30 30 30 43 21) by decide).trans ha
    have upper : a ≤ (30:ℤ) :=
      hb.trans (show min (30:ℤ) (last 30 43 21) ≤ 30 by decide)
    rcases (show a = 22 ∨ a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h21_22
    · exact h21_23
    · exact h21_24
    · exact h21_25
    · exact h21_26
    · exact h21_27
    · exact h21_28
    · exact h21_29
    · exact h21_30

end SquareFold.Middle.FinalScan
