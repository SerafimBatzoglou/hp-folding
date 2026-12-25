module

public import HP3D.CompactSlotLower

/-! A quadratic correction pays for the impossible mixed corners of the two scan triangles. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Adjusted

def penalty (x n m : ℝ) := 3*x*x-4*x*(n+m)+6*n*m

theorem safe {x n m : ℝ} (l : n ≤ 2*m) (r : m ≤ 2*n) :
    0 ≤ penalty x n m := by
  have e : 3*penalty x n m =
      (3*x-2*(n+m))^2 + 2*(2*n-m)*(2*m-n) := by
    unfold penalty
    ring
  have p := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr l)
  linarith only [p,e,sq_nonneg (3*x-2*(n+m))]

def credit (μ R x n m u w : ℝ) :=
  Cubic.gain μ R x n m u w - 17/25*penalty x n m

theorem valid {x n m : ℝ} (l : n ≤ 2*m) (r : m ≤ 2*n) (μ R u w : ℝ) :
    credit μ R x n m u w ≤ Cubic.gain μ R x n m u w :=
  sub_le_self _ (mul_nonneg (by norm_num) (safe l r))

variable {μ R x d n m u w : ℝ}

theorem swap (μ R x n m u w : ℝ) : credit μ R x n m u w = credit μ R x m n w u := by
  unfold credit penalty
  rw [Cubic.swap μ R x n m u w]
  ring

theorem blend (x0 : 0 < x) (u0 : 0 ≤ u) (un : u ≤ n) (nx : n ≤ x)
    (a : d ≤ credit μ R x 0 m 0 w) (b : d ≤ credit μ R x x m 0 w)
    (c : d ≤ credit μ R x x m x w) :
    d ≤ credit μ R x n m u w := by
  have eq : x*credit μ R x n m u w =
      (x-n)*credit μ R x 0 m 0 w + (n-u)*credit μ R x x m 0 w +
        u*credit μ R x x m x w := by
    unfold credit penalty Cubic.gain Cubic.side
    ring
  apply le_of_mul_le_mul_left _ x0
  rw [eq,show x*d=(x-n)*d+(n-u)*d+u*d by ring]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr nx))
    (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr un))) (mul_le_mul_of_nonneg_left c u0)

theorem cover (x0 : 0 < x) (u0 : 0 ≤ u) (w0 : 0 ≤ w)
    (un : u ≤ n) (wm : w ≤ m) (nx : n ≤ x) (mx : m ≤ x)
    (a : d ≤ credit μ R x 0 0 0 0)
    (b : d ≤ credit μ R x 0 x 0 0)
    (c : d ≤ credit μ R x 0 x 0 x)
    (e : d ≤ credit μ R x x x 0 0)
    (f : d ≤ credit μ R x x x 0 x)
    (g : d ≤ credit μ R x x x x x) :
    d ≤ credit μ R x n m u w := by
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

end Adjusted

end
end HP3D.Profile.Compact
