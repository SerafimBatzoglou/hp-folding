module

public import HP3D.CompactScanBound

/-! It suffices to compare the three extreme pairs in each scan. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Cubic

variable {μ R x d n m u w : ℝ}

theorem swap (μ R x n m u w : ℝ) : gain μ R x n m u w = gain μ R x m n w u := by
  unfold gain
  ring

theorem blend (x0 : 0 < x) (u0 : 0 ≤ u) (un : u ≤ n) (nx : n ≤ x)
    (a : d ≤ gain μ R x 0 m 0 w) (b : d ≤ gain μ R x x m 0 w)
    (c : d ≤ gain μ R x x m x w) :
    d ≤ gain μ R x n m u w := by
  have eq : x*gain μ R x n m u w =
      (x-n)*gain μ R x 0 m 0 w + (n-u)*gain μ R x x m 0 w +
        u*gain μ R x x m x w := by
    unfold gain side
    ring
  apply le_of_mul_le_mul_left _ x0
  rw [eq,show x*d=(x-n)*d+(n-u)*d+u*d by ring]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr nx))
    (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr un))) (mul_le_mul_of_nonneg_left c u0)

theorem cover (x0 : 0 < x) (u0 : 0 ≤ u) (w0 : 0 ≤ w)
    (un : u ≤ n) (wm : w ≤ m) (nx : n ≤ x) (mx : m ≤ x)
    (a : d ≤ gain μ R x 0 0 0 0)
    (b : d ≤ gain μ R x 0 x 0 0)
    (c : d ≤ gain μ R x 0 x 0 x)
    (e : d ≤ gain μ R x x x 0 0)
    (f : d ≤ gain μ R x x x 0 x)
    (g : d ≤ gain μ R x x x x x) :
    d ≤ gain μ R x n m u w := by
  apply blend x0 u0 un nx
  · rw [swap]
    apply blend x0 w0 wm mx a
    · rwa [swap]
    rwa [swap]
  · rw [swap]
    apply blend x0 w0 wm mx b e
    rwa [swap]
  rw [swap]
  exact blend x0 w0 wm mx c f g

end Cubic

end
end HP3D.Profile.Compact
