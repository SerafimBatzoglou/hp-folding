module

public import SquareFold.DirectSegment
public import SquareFold.MixedScan

@[expose] public section
namespace SquareFold.Middle.MixedScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem cellsR (l r : ℤ)
    (h16_23 : Sparse.band (mixCut 23) l r 31 32 31 45 16 23 = true)
    (h16_24 : Sparse.band (mixCut 23) l r 31 32 31 45 16 24 = true)
    (h16_25 : Sparse.band (mixCut 23) l r 31 32 31 45 16 25 = true)
    (h16_26 : Sparse.band (mixCut 23) l r 31 32 31 45 16 26 = true)
    (h16_27 : Sparse.band (mixCut 23) l r 31 32 31 45 16 27 = true)
    (h16_28 : Sparse.band (mixCut 23) l r 31 32 31 45 16 28 = true)
    (h16_29 : Sparse.band (mixCut 23) l r 31 32 31 45 16 29 = true)
    (h16_30 : Sparse.band (mixCut 23) l r 31 32 31 45 16 30 = true)
    (h16_31 : Sparse.band (mixCut 23) l r 31 32 31 45 16 31 = true)
    (h17_23 : Sparse.band (mixCut 23) l r 31 32 31 45 17 23 = true)
    (h17_24 : Sparse.band (mixCut 23) l r 31 32 31 45 17 24 = true)
    (h17_25 : Sparse.band (mixCut 23) l r 31 32 31 45 17 25 = true)
    (h17_26 : Sparse.band (mixCut 23) l r 31 32 31 45 17 26 = true)
    (h17_27 : Sparse.band (mixCut 23) l r 31 32 31 45 17 27 = true)
    (h17_28 : Sparse.band (mixCut 23) l r 31 32 31 45 17 28 = true)
    (h17_29 : Sparse.band (mixCut 23) l r 31 32 31 45 17 29 = true)
    (h17_30 : Sparse.band (mixCut 23) l r 31 32 31 45 17 30 = true)
    (h17_31 : Sparse.band (mixCut 23) l r 31 32 31 45 17 31 = true)
    (h17_32 : Sparse.band (mixCut 23) l r 31 32 31 45 17 32 = true)
    (h18_23 : Sparse.band (mixCut 23) l r 31 32 31 45 18 23 = true)
    (h18_24 : Sparse.band (mixCut 23) l r 31 32 31 45 18 24 = true)
    (h18_25 : Sparse.band (mixCut 23) l r 31 32 31 45 18 25 = true)
    (h18_26 : Sparse.band (mixCut 23) l r 31 32 31 45 18 26 = true)
    (h18_27 : Sparse.band (mixCut 23) l r 31 32 31 45 18 27 = true)
    (h18_28 : Sparse.band (mixCut 23) l r 31 32 31 45 18 28 = true)
    (h18_29 : Sparse.band (mixCut 23) l r 31 32 31 45 18 29 = true)
    (h18_30 : Sparse.band (mixCut 23) l r 31 32 31 45 18 30 = true)
    (h18_31 : Sparse.band (mixCut 23) l r 31 32 31 45 18 31 = true)
    (h18_32 : Sparse.band (mixCut 23) l r 31 32 31 45 18 32 = true)
    (h19_23 : Sparse.band (mixCut 23) l r 31 32 31 45 19 23 = true)
    (h19_24 : Sparse.band (mixCut 23) l r 31 32 31 45 19 24 = true)
    (h19_25 : Sparse.band (mixCut 23) l r 31 32 31 45 19 25 = true)
    (h19_26 : Sparse.band (mixCut 23) l r 31 32 31 45 19 26 = true)
    (h19_27 : Sparse.band (mixCut 23) l r 31 32 31 45 19 27 = true)
    (h19_28 : Sparse.band (mixCut 23) l r 31 32 31 45 19 28 = true)
    (h19_29 : Sparse.band (mixCut 23) l r 31 32 31 45 19 29 = true)
    (h19_30 : Sparse.band (mixCut 23) l r 31 32 31 45 19 30 = true)
    (h19_31 : Sparse.band (mixCut 23) l r 31 32 31 45 19 31 = true)
    (h19_32 : Sparse.band (mixCut 23) l r 31 32 31 45 19 32 = true)
    (h20_22 : Sparse.band (mixCut 23) l r 31 32 31 45 20 22 = true)
    (h20_23 : Sparse.band (mixCut 23) l r 31 32 31 45 20 23 = true)
    (h20_24 : Sparse.band (mixCut 23) l r 31 32 31 45 20 24 = true)
    (h20_25 : Sparse.band (mixCut 23) l r 31 32 31 45 20 25 = true)
    (h20_26 : Sparse.band (mixCut 23) l r 31 32 31 45 20 26 = true)
    (h20_27 : Sparse.band (mixCut 23) l r 31 32 31 45 20 27 = true)
    (h20_28 : Sparse.band (mixCut 23) l r 31 32 31 45 20 28 = true)
    (h20_29 : Sparse.band (mixCut 23) l r 31 32 31 45 20 29 = true)
    (h20_30 : Sparse.band (mixCut 23) l r 31 32 31 45 20 30 = true)
    (h20_31 : Sparse.band (mixCut 23) l r 31 32 31 45 20 31 = true)
    (h20_32 : Sparse.band (mixCut 23) l r 31 32 31 45 20 32 = true)
    (h21_22 : Sparse.band (mixCut 23) l r 31 32 31 45 21 22 = true)
    (h21_23 : Sparse.band (mixCut 23) l r 31 32 31 45 21 23 = true)
    (h21_24 : Sparse.band (mixCut 23) l r 31 32 31 45 21 24 = true)
    (h21_25 : Sparse.band (mixCut 23) l r 31 32 31 45 21 25 = true)
    (h21_26 : Sparse.band (mixCut 23) l r 31 32 31 45 21 26 = true)
    (h21_27 : Sparse.band (mixCut 23) l r 31 32 31 45 21 27 = true)
    (h21_28 : Sparse.band (mixCut 23) l r 31 32 31 45 21 28 = true)
    (h21_29 : Sparse.band (mixCut 23) l r 31 32 31 45 21 29 = true)
    (h21_30 : Sparse.band (mixCut 23) l r 31 32 31 45 21 30 = true)
    (h21_31 : Sparse.band (mixCut 23) l r 31 32 31 45 21 31 = true)
    (h21_32 : Sparse.band (mixCut 23) l r 31 32 31 45 21 32 = true)
    (h22_23 : Sparse.band (mixCut 23) l r 31 32 31 45 22 23 = true)
    (h22_24 : Sparse.band (mixCut 23) l r 31 32 31 45 22 24 = true)
    (h22_25 : Sparse.band (mixCut 23) l r 31 32 31 45 22 25 = true)
    (h22_26 : Sparse.band (mixCut 23) l r 31 32 31 45 22 26 = true)
    (h22_27 : Sparse.band (mixCut 23) l r 31 32 31 45 22 27 = true)
    (h22_28 : Sparse.band (mixCut 23) l r 31 32 31 45 22 28 = true)
    (h22_29 : Sparse.band (mixCut 23) l r 31 32 31 45 22 29 = true)
    (h22_30 : Sparse.band (mixCut 23) l r 31 32 31 45 22 30 = true)
    (h22_31 : Sparse.band (mixCut 23) l r 31 32 31 45 22 31 = true)
    (h22_32 : Sparse.band (mixCut 23) l r 31 32 31 45 22 32 = true) :
    Direct.segment (mixCut 23) 31 32 31 23 l r := by
  apply Direct.one
  unfold Direct.inside
  dsimp only
  refine Bool.and_eq_true_iff.mpr ⟨by decide,between_intro ?_⟩
  intro b lo hi
  change (16:ℤ) ≤ b at lo
  change b ≤ (22:ℤ) at hi
  rcases (show b = 16 ∨ b = 17 ∨ b = 18 ∨ b = 19 ∨ b = 20 ∨ b = 21 ∨ b = 22 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply between_intro
    intro a ha hb
    have lower : (23:ℤ) ≤ a :=
      (show (23:ℤ) ≤ max (16+1) (Scan.start 31 32 31 45 16) by decide).trans ha
    have upper : a ≤ (31:ℤ) :=
      hb.trans (show min (32:ℤ) (last 31 45 16) ≤ 31 by decide)
    rcases (show a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 ∨ a = 31 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h16_23
    · exact h16_24
    · exact h16_25
    · exact h16_26
    · exact h16_27
    · exact h16_28
    · exact h16_29
    · exact h16_30
    · exact h16_31
  · apply between_intro
    intro a ha hb
    have lower : (23:ℤ) ≤ a :=
      (show (23:ℤ) ≤ max (17+1) (Scan.start 31 32 31 45 17) by decide).trans ha
    have upper : a ≤ (32:ℤ) :=
      hb.trans (show min (32:ℤ) (last 31 45 17) ≤ 32 by decide)
    rcases (show a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 ∨ a = 31 ∨ a = 32 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h17_23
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
    intro a ha hb
    have lower : (23:ℤ) ≤ a :=
      (show (23:ℤ) ≤ max (18+1) (Scan.start 31 32 31 45 18) by decide).trans ha
    have upper : a ≤ (32:ℤ) :=
      hb.trans (show min (32:ℤ) (last 31 45 18) ≤ 32 by decide)
    rcases (show a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 ∨ a = 31 ∨ a = 32 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h18_23
    · exact h18_24
    · exact h18_25
    · exact h18_26
    · exact h18_27
    · exact h18_28
    · exact h18_29
    · exact h18_30
    · exact h18_31
    · exact h18_32
  · apply between_intro
    intro a ha hb
    have lower : (23:ℤ) ≤ a :=
      (show (23:ℤ) ≤ max (19+1) (Scan.start 31 32 31 45 19) by decide).trans ha
    have upper : a ≤ (32:ℤ) :=
      hb.trans (show min (32:ℤ) (last 31 45 19) ≤ 32 by decide)
    rcases (show a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 ∨ a = 31 ∨ a = 32 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h19_23
    · exact h19_24
    · exact h19_25
    · exact h19_26
    · exact h19_27
    · exact h19_28
    · exact h19_29
    · exact h19_30
    · exact h19_31
    · exact h19_32
  · apply between_intro
    intro a ha hb
    have lower : (22:ℤ) ≤ a :=
      (show (22:ℤ) ≤ max (20+1) (Scan.start 31 32 31 45 20) by decide).trans ha
    have upper : a ≤ (32:ℤ) :=
      hb.trans (show min (32:ℤ) (last 31 45 20) ≤ 32 by decide)
    rcases (show a = 22 ∨ a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 ∨ a = 31 ∨ a = 32 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h20_22
    · exact h20_23
    · exact h20_24
    · exact h20_25
    · exact h20_26
    · exact h20_27
    · exact h20_28
    · exact h20_29
    · exact h20_30
    · exact h20_31
    · exact h20_32
  · apply between_intro
    intro a ha hb
    have lower : (22:ℤ) ≤ a :=
      (show (22:ℤ) ≤ max (21+1) (Scan.start 31 32 31 45 21) by decide).trans ha
    have upper : a ≤ (32:ℤ) :=
      hb.trans (show min (32:ℤ) (last 31 45 21) ≤ 32 by decide)
    rcases (show a = 22 ∨ a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 ∨ a = 31 ∨ a = 32 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h21_22
    · exact h21_23
    · exact h21_24
    · exact h21_25
    · exact h21_26
    · exact h21_27
    · exact h21_28
    · exact h21_29
    · exact h21_30
    · exact h21_31
    · exact h21_32
  · apply between_intro
    intro a ha hb
    have lower : (23:ℤ) ≤ a :=
      (show (23:ℤ) ≤ max (22+1) (Scan.start 31 32 31 45 22) by decide).trans ha
    have upper : a ≤ (32:ℤ) :=
      hb.trans (show min (32:ℤ) (last 31 45 22) ≤ 32 by decide)
    rcases (show a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 28 ∨ a = 29 ∨ a = 30 ∨ a = 31 ∨ a = 32 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h22_23
    · exact h22_24
    · exact h22_25
    · exact h22_26
    · exact h22_27
    · exact h22_28
    · exact h22_29
    · exact h22_30
    · exact h22_31
    · exact h22_32

end SquareFold.Middle.MixedScan
