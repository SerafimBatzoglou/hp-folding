module

public import SquareFold.PairedRuns

/-! Cap just the larger lower bound in the paired charge. -/
@[expose] public section
namespace SquareFold.Middle

def trimLimit (E F M B : ℤ) := (8*min E F+6*M+6-B)/6

def trimCharge (E F M B : ℤ) :=
  2*min E F+2*min (max E F) (trimLimit E F M B)-2*M-2

end SquareFold.Middle
namespace SquareFold.Large.Parts
open Middle

theorem trimmed {xs ys : List ℕ} {E F M B : ℤ}
    (l : Parts xs M) (t : Parts ys M) (pos : 1 ≤ M)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ)) (big : M < min E F)
    (cost : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ B)
    (room : B ≤ 2*min E F+6*M+6) :
    trimCharge E F M B + xs.length*(ys.length:ℤ) ≤ 2*(runPairs xs ys:ℤ) := by
  let T := trimLimit E F M B
  have low : min E F ≤ T := by unfold T trimLimit; omega
  have r : min (min E T) (min F T) = min E F := by omega
  have k : B+6*max (min E T) (min F T) ≤ 8*min (min E T) (min F T)+6*M+6 := by
    rw [r]
    have hi : max (min E T) (min F T) ≤ T := max_le (min_le_right _ _) (min_le_right _ _)
    have : 6*T ≤ 8*min E F+6*M+6-B := by unfold T trimLimit; omega
    omega
  have a := l.paired t pos ((min_le_left E T).trans e) ((min_le_left F T).trans f)
    (by rw [r]; exact big) cost k
  change 2*min E F+2*min (max E F) T-2*M-2 + _ ≤ _
  omega

end SquareFold.Large.Parts
