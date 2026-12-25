module

public import HP3D.CompactFourData

/-! Two lower factors can be negative. Control the square of their difference before taking the tangent. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Four

def tangent (θ D w r v : ℝ) := θ*(2*D+w)-θ^2-r/8-17*v/400

theorem line {x y θ D w r v : ℝ} (px : 0 ≤ x) (py : 0 ≤ y)
    (fx : D+w ≤ x) (fy : D ≤ y) (a : -(3/2)*v ≤ w) (b : w ≤ r)
    (p : 0 ≤ v) (q : v ≤ 3/40) (u : 0 ≤ r) (t : r ≤ 1/2) (j : 0 ≤ θ) :
    tangent θ D w r v ≤ x*y := by
  have cap : w^2 ≤ r/2+17*v/100 := by
    rcases le_total w 0 with h|h
    · have e := mul_le_mul (neg_le_neg a) (neg_le_neg a) (neg_nonneg.mpr h)
        (by linarith only [p])
      linarith only [e,mul_le_mul_of_nonneg_left q p,p,u]
    have e := mul_le_mul b (b.trans t) h u
    linarith only [e,p]
  unfold tangent
  have easy : θ*(2*D+w)-θ^2-r/8-17*v/400 ≤ (D+w)*D := by
    linarith only [cap,sq_nonneg (D+w/2-θ)]
  rcases le_total 0 D with d|d
  · exact easy.trans (mul_le_mul fx fy d px)
  rcases le_total 0 (D+w) with f|f
  · exact easy.trans ((mul_nonpos_of_nonneg_of_nonpos f d).trans (mul_nonneg px py))
  have neg := mul_nonpos_of_nonneg_of_nonpos j (show 2*D+w ≤ 0 by linarith only [d,f])
  exact le_trans (b:=0) (by linarith only [neg,sq_nonneg θ,p,u]) (mul_nonneg px py)

def low (z : ℕ → ℝ) (i : ℕ) (θ : ℝ) :=
  tangent θ (1-z 2-2*z 3) (z 3+z (i+61)-2*z 4+Merge.loss z i) (z 3) (z 4)

def high (z : ℕ → ℝ) (i : ℕ) (θ : ℝ) :=
  tangent θ (1-z 2-z 3) (z 3+z (i+61)-2*z 4) (z 3) (z 4)

end Four

end
end HP3D.Profile.Compact
