module

public import HP3D.CompactScanSimplex

/-! Reconstruct all ten common statistics and the twelve directional run counts. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

/-- Linear reconstruction of the common statistics from simplex coordinates. -/
def features (b : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => ∑ i ∈ range 10, p i
  | 1 => b*(1*p 3/2+2*p 4/3+3*p 5/4+4*p 6/5+5*p 7/6+6*p 8/7+p 9)
  | 2 => b*((∑ i ∈ range 10, p i)-p 0)
  | 3 => b*p 1
  | 4 => b*(p 3/2+p 4/3+p 5/4+p 6/5+p 7/6+p 8/7)
  | 5 => b*(p 4/3+p 5/4+p 6/5+p 7/6+p 8/7)
  | 6 => b*(p 5/4+p 6/5+p 7/6+p 8/7)
  | 7 => b*(p 6/5+p 7/6+p 8/7)
  | 8 => b*(p 7/6+p 8/7)
  | 9 => b*(p 8/7)
  | _ => 0

def common (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => z 1
  | 2 => z 2
  | 3 => groups z
  | 4 => mean z 29
  | 5 => mean z 52
  | 6 => mean z 71
  | 7 => mean z 187
  | 8 => mean z 199
  | 9 => mean z 203
  | _ => 0

theorem recover_common (z : ℕ → ℝ) {b : ℝ} (pos : 0 < b) :
    features b (masses z b) = common z := by
  funext i
  unfold features
  split
  · exact masses_one z pos
  · norm_num [common,masses,supply,dev,terms,Dual.amount]
    field_simp
    ring
  · rw [masses_one _ pos]
    norm_num [common,masses]
    field_simp
  all_goals
    norm_num [common,masses,mean,supply,dev,terms,Dual.amount]
  all_goals field_simp
  all_goals ring

/-- From common statistics and signed deviations, restore each threshold count. -/
def restore (y d : ℕ → ℝ) (s : ℝ) (k : ℕ) := y (4+k)+s*d (9+k)/2

theorem forward (z : ℕ → ℝ) :
    restore (common z) (dev z) 1 0 = z 29 ∧
    restore (common z) (dev z) 1 1 = z 52 ∧
    restore (common z) (dev z) 1 2 = z 71 ∧
    restore (common z) (dev z) 1 3 = z 187 ∧
    restore (common z) (dev z) 1 4 = z 199 ∧
    restore (common z) (dev z) 1 5 = z 203 := by
  norm_num [restore,common,dev,terms,Dual.amount,mean]
  repeat' first | constructor | ring

theorem backward (z : ℕ → ℝ) :
    restore (common z) (dev z) (-1) 0 = z 315 ∧
    restore (common z) (dev z) (-1) 1 = z 338 ∧
    restore (common z) (dev z) (-1) 2 = z 357 ∧
    restore (common z) (dev z) (-1) 3 = z 473 ∧
    restore (common z) (dev z) (-1) 4 = z 485 ∧
    restore (common z) (dev z) (-1) 5 = z 489 := by
  norm_num [restore,common,dev,terms,Dual.amount,mean]
  repeat' first | constructor | ring

end Scan

end
end HP3D.Profile.Compact
