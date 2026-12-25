module

public import HP3D.CompactScanMeans

/-! Recover all 26 coordinates in the full score comparison. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

def original (y d : ℕ → ℝ) := y 3+(d 1+d 2)/2

def expand (y d : ℕ → ℝ) : ℕ → ℝ
  | 0 => y 0-y 2-original y d
  | 1 => original y d-d 0/2
  | 2 => y 2-y 1-d 0
  | 3 => d 0
  | 4 => restore y d 1 0-restore y d 1 1-d 5
  | 5 => d 5
  | 6 => d 3-d 5
  | 7 => restore y d 1 1-restore y d 1 2
  | 8 => restore y d 1 2-restore y d 1 3
  | 9 => y 1-restore y d 1 0-restore y d 1 1-restore y d 1 2-restore y d 1 3-restore y d 1 4-restore y d 1 5
  | 10 => d 1
  | 11 => restore y d (-1) 0-restore y d (-1) 1-d 6
  | 12 => d 6
  | 13 => d 4-d 6
  | 14 => restore y d (-1) 1-restore y d (-1) 2
  | 15 => restore y d (-1) 2-restore y d (-1) 3
  | 16 => y 1-restore y d (-1) 0-restore y d (-1) 1-restore y d (-1) 2-restore y d (-1) 3-restore y d (-1) 4-restore y d (-1) 5
  | 17 => d 2
  | 18 => original y d-d 1-d 7
  | 19 => original y d-d 2-d 8
  | 20 => restore y d 1 3-restore y d 1 4
  | 21 => restore y d (-1) 3-restore y d (-1) 4
  | 22 => restore y d 1 4-restore y d 1 5
  | 23 => restore y d (-1) 4-restore y d (-1) 5
  | 24 => restore y d 1 5
  | 25 => restore y d (-1) 5
  | _ => 0

/-- The 26 counts of SIX_PAYMENTS on a normalized flow. -/
def counts (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1-z 2-z 3
  | 1 => z 3-z 4/2
  | 2 => z 2-z 1-z 4
  | 3 => z 4
  | 4 => z 29-z 42
  | 5 => z 42-z 52
  | 6 => z 61+z 52-z 42
  | 7 => z 52-z 71
  | 8 => z 71-z 187
  | 9 => z 1-z 29-z 52-z 71-z 187-z 199-z 203
  | 10 => Merge.loss z 0
  | 11 => z 315-z 328
  | 12 => z 328-z 338
  | 13 => z 347+z 338-z 328
  | 14 => z 338-z 357
  | 15 => z 357-z 473
  | 16 => z 1-z 315-z 338-z 357-z 473-z 485-z 489
  | 17 => Merge.loss z 286
  | 18 => z 31
  | 19 => z 317
  | 20 => z 187-z 199
  | 21 => z 473-z 485
  | 22 => z 199-z 203
  | 23 => z 485-z 489
  | 24 => z 203
  | 25 => z 489
  | _ => 0

theorem recover_original (z : ℕ → ℝ) : original (common z) (dev z) = z 3 := by
  norm_num [original,common,dev,terms,Dual.amount,groups,Merge.loss]
  ring

theorem reconstruct (z : ℕ → ℝ) {b : ℝ} (pos : 0 < b) :
    expand (features b (masses z b)) (dev z) = counts z := by
  rw [recover_common z pos]
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := forward z
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := backward z
  funext i
  unfold expand
  split <;> simp only [counts,recover_original,a0,a1,a2,a3,a4,a5,b0,b1,b2,b3,b4,b5]
  all_goals norm_num [common,dev,terms,Dual.amount,Merge.loss]
  all_goals ring

end Scan

end
end HP3D.Profile.Compact
