module

public import SquareFold.WideArc9Split

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem full22 (q : ℤ)
    (h33 : Sparse.band (wideArcCut 31) q q 43 43 43 61 22 33 = true)
    (h34 : Sparse.band (wideArcCut 31) q q 43 43 43 61 22 34 = true)
    (h35 : Sparse.band (wideArcCut 31) q q 43 43 43 61 22 35 = true)
    (h36 : Sparse.band (wideArcCut 31) q q 43 43 43 61 22 36 = true)
    (h37 : Sparse.band (wideArcCut 31) q q 43 43 43 61 22 37 = true)
    (h38 : Sparse.band (wideArcCut 31) q q 43 43 43 61 22 38 = true)
    (h39 : Sparse.band (wideArcCut 31) q q 43 43 43 61 22 39 = true)
    (h40 : Sparse.band (wideArcCut 31) q q 43 43 43 61 22 40 = true) :
    row q 22 = true := by
  apply between_intro
  intro i l r
  have lo : (33:ℤ) ≤ i := (show (33:ℤ) ≤ Scan.start 43 43 43 61 22 by decide).trans l
  have hi : i ≤ (40:ℤ) := r.trans (show min (43:ℤ) (last 43 61 22) ≤ 40 by decide)
  rcases (show i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40

theorem full23 (q : ℤ)
    (h33 : Sparse.band (wideArcCut 31) q q 43 43 43 61 23 33 = true)
    (h34 : Sparse.band (wideArcCut 31) q q 43 43 43 61 23 34 = true)
    (h35 : Sparse.band (wideArcCut 31) q q 43 43 43 61 23 35 = true)
    (h36 : Sparse.band (wideArcCut 31) q q 43 43 43 61 23 36 = true)
    (h37 : Sparse.band (wideArcCut 31) q q 43 43 43 61 23 37 = true)
    (h38 : Sparse.band (wideArcCut 31) q q 43 43 43 61 23 38 = true)
    (h39 : Sparse.band (wideArcCut 31) q q 43 43 43 61 23 39 = true)
    (h40 : Sparse.band (wideArcCut 31) q q 43 43 43 61 23 40 = true) :
    row q 23 = true := by
  apply between_intro
  intro i l r
  have lo : (33:ℤ) ≤ i := (show (33:ℤ) ≤ Scan.start 43 43 43 61 23 by decide).trans l
  have hi : i ≤ (40:ℤ) := r.trans (show min (43:ℤ) (last 43 61 23) ≤ 40 by decide)
  rcases (show i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40

theorem full24 (q : ℤ)
    (h33 : Sparse.band (wideArcCut 31) q q 43 43 43 61 24 33 = true)
    (h34 : Sparse.band (wideArcCut 31) q q 43 43 43 61 24 34 = true)
    (h35 : Sparse.band (wideArcCut 31) q q 43 43 43 61 24 35 = true)
    (h36 : Sparse.band (wideArcCut 31) q q 43 43 43 61 24 36 = true)
    (h37 : Sparse.band (wideArcCut 31) q q 43 43 43 61 24 37 = true)
    (h38 : Sparse.band (wideArcCut 31) q q 43 43 43 61 24 38 = true)
    (h39 : Sparse.band (wideArcCut 31) q q 43 43 43 61 24 39 = true)
    (h40 : Sparse.band (wideArcCut 31) q q 43 43 43 61 24 40 = true)
    (h41 : Sparse.band (wideArcCut 31) q q 43 43 43 61 24 41 = true) :
    row q 24 = true := by
  apply between_intro
  intro i l r
  have lo : (33:ℤ) ≤ i := (show (33:ℤ) ≤ Scan.start 43 43 43 61 24 by decide).trans l
  have hi : i ≤ (41:ℤ) := r.trans (show min (43:ℤ) (last 43 61 24) ≤ 41 by decide)
  rcases (show i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41

theorem full25 (q : ℤ)
    (h34 : Sparse.band (wideArcCut 31) q q 43 43 43 61 25 34 = true)
    (h35 : Sparse.band (wideArcCut 31) q q 43 43 43 61 25 35 = true)
    (h36 : Sparse.band (wideArcCut 31) q q 43 43 43 61 25 36 = true)
    (h37 : Sparse.band (wideArcCut 31) q q 43 43 43 61 25 37 = true)
    (h38 : Sparse.band (wideArcCut 31) q q 43 43 43 61 25 38 = true)
    (h39 : Sparse.band (wideArcCut 31) q q 43 43 43 61 25 39 = true)
    (h40 : Sparse.band (wideArcCut 31) q q 43 43 43 61 25 40 = true)
    (h41 : Sparse.band (wideArcCut 31) q q 43 43 43 61 25 41 = true) :
    row q 25 = true := by
  apply between_intro
  intro i l r
  have lo : (34:ℤ) ≤ i := (show (34:ℤ) ≤ Scan.start 43 43 43 61 25 by decide).trans l
  have hi : i ≤ (41:ℤ) := r.trans (show min (43:ℤ) (last 43 61 25) ≤ 41 by decide)
  rcases (show i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41

theorem full26 (q : ℤ)
    (h34 : Sparse.band (wideArcCut 31) q q 43 43 43 61 26 34 = true)
    (h35 : Sparse.band (wideArcCut 31) q q 43 43 43 61 26 35 = true)
    (h36 : Sparse.band (wideArcCut 31) q q 43 43 43 61 26 36 = true)
    (h37 : Sparse.band (wideArcCut 31) q q 43 43 43 61 26 37 = true)
    (h38 : Sparse.band (wideArcCut 31) q q 43 43 43 61 26 38 = true)
    (h39 : Sparse.band (wideArcCut 31) q q 43 43 43 61 26 39 = true)
    (h40 : Sparse.band (wideArcCut 31) q q 43 43 43 61 26 40 = true)
    (h41 : Sparse.band (wideArcCut 31) q q 43 43 43 61 26 41 = true)
    (h42 : Sparse.band (wideArcCut 31) q q 43 43 43 61 26 42 = true) :
    row q 26 = true := by
  apply between_intro
  intro i l r
  have lo : (34:ℤ) ≤ i := (show (34:ℤ) ≤ Scan.start 43 43 43 61 26 by decide).trans l
  have hi : i ≤ (42:ℤ) := r.trans (show min (43:ℤ) (last 43 61 26) ≤ 42 by decide)
  rcases (show i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42

theorem full27 (q : ℤ)
    (h35 : Sparse.band (wideArcCut 31) q q 43 43 43 61 27 35 = true)
    (h36 : Sparse.band (wideArcCut 31) q q 43 43 43 61 27 36 = true)
    (h37 : Sparse.band (wideArcCut 31) q q 43 43 43 61 27 37 = true)
    (h38 : Sparse.band (wideArcCut 31) q q 43 43 43 61 27 38 = true)
    (h39 : Sparse.band (wideArcCut 31) q q 43 43 43 61 27 39 = true)
    (h40 : Sparse.band (wideArcCut 31) q q 43 43 43 61 27 40 = true)
    (h41 : Sparse.band (wideArcCut 31) q q 43 43 43 61 27 41 = true)
    (h42 : Sparse.band (wideArcCut 31) q q 43 43 43 61 27 42 = true) :
    row q 27 = true := by
  apply between_intro
  intro i l r
  have lo : (35:ℤ) ≤ i := (show (35:ℤ) ≤ Scan.start 43 43 43 61 27 by decide).trans l
  have hi : i ≤ (42:ℤ) := r.trans (show min (43:ℤ) (last 43 61 27) ≤ 42 by decide)
  rcases (show i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42

theorem full28 (q : ℤ)
    (h37 : Sparse.band (wideArcCut 31) q q 43 43 43 61 28 37 = true)
    (h38 : Sparse.band (wideArcCut 31) q q 43 43 43 61 28 38 = true)
    (h39 : Sparse.band (wideArcCut 31) q q 43 43 43 61 28 39 = true)
    (h40 : Sparse.band (wideArcCut 31) q q 43 43 43 61 28 40 = true)
    (h41 : Sparse.band (wideArcCut 31) q q 43 43 43 61 28 41 = true)
    (h42 : Sparse.band (wideArcCut 31) q q 43 43 43 61 28 42 = true)
    (h43 : Sparse.band (wideArcCut 31) q q 43 43 43 61 28 43 = true) :
    row q 28 = true := by
  apply between_intro
  intro i l r
  have lo : (37:ℤ) ≤ i := (show (37:ℤ) ≤ Scan.start 43 43 43 61 28 by decide).trans l
  have hi : i ≤ (43:ℤ) := r.trans (show min (43:ℤ) (last 43 61 28) ≤ 43 by decide)
  rcases (show i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43

theorem full29 (q : ℤ)
    (h41 : Sparse.band (wideArcCut 31) q q 43 43 43 61 29 41 = true)
    (h42 : Sparse.band (wideArcCut 31) q q 43 43 43 61 29 42 = true)
    (h43 : Sparse.band (wideArcCut 31) q q 43 43 43 61 29 43 = true) :
    row q 29 = true := by
  apply between_intro
  intro i l r
  have lo : (41:ℤ) ≤ i := (show (41:ℤ) ≤ Scan.start 43 43 43 61 29 by decide).trans l
  have hi : i ≤ (43:ℤ) := r.trans (show min (43:ℤ) (last 43 61 29) ≤ 43 by decide)
  rcases (show i = 41 ∨ i = 42 ∨ i = 43 by omega) with
    rfl|rfl|rfl
  · exact h41
  · exact h42
  · exact h43

end SquareFold.Middle.WideArcScan
