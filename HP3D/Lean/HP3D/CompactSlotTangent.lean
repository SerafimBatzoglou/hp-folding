module

public import HP3D.CompactSlotData

/-! Pay pairs of slot classes at a common price, including the case of a negative tangent. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Slot

def tangent (g r v : ℝ) := 4/5*(1-g-2*r-v/2)-4/25-v/32

theorem line {g r v a b : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 1/8)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h : 1 ≤ a+g+r+r+v) (k : 1 ≤ b+g+r+r) :
    tangent g r v ≤ a*b := by
  unfold tangent
  rcases le_total v (1-g-2*r) with e|e
  · have p := mul_le_mul (show 1-g-2*r-v ≤ a by linarith only [h])
      (show 1-g-2*r ≤ b by linarith only [k]) (v0.trans e) a0
    have q := sq_nonneg (1-g-2*r-v/2-2/5)
    have t := mul_le_mul_of_nonneg_left v1 v0
    linarith only [p,q,t]
  linarith only [e,v1,mul_nonneg a0 b0]

def pair (z : ℕ → ℝ) (i j k : ℕ) (a b : ℝ) :=
  z (i+120)*z (j+122)*z (j+k)*a + z (i+121)*z (j+123)*z (j+(k+1))*b

theorem common {z : ℕ → ℝ} {i j k : ℕ} (p : ∀ l, 0 ≤ z l)
    (d : Data z i) (e : Data z j) (v : z 4 ≤ 1/8)
    {a b t u : ℝ} (ht : 0 ≤ t) (ha : t ≤ a) (hb : t ≤ b)
    (hu : u = z (j+k)+z (j+(k+1))) :
    tangent (z 2) (z 3) (z 4) * (t*u) ≤ pair z i j k a b := by
  have x := line (p _) v (p _) (p _) d.emptyA e.emptyB
  have y := x.trans (mul_le_mul d.extendA e.extendB (p _) (p _))
  rw [hu,pair,mul_add,mul_add]
  apply add_le_add
  · rw [mul_comm t,mul_assoc (z (i+120)*_)]
    exact mul_le_mul x (mul_le_mul_of_nonneg_left ha (p _)) (mul_nonneg (p _) ht)
      (mul_nonneg (p _) (p _))
  rw [mul_comm t,mul_assoc (z (i+121)*_)]
  exact mul_le_mul y (mul_le_mul_of_nonneg_left hb (p _)) (mul_nonneg (p _) ht)
    (mul_nonneg (p _) (p _))

def first (z : ℕ → ℝ) (i j : ℕ) :=
  pair z i j 124 (z (i+134))
    (2*z (i+136)+z (i+137)+z (j+25)*z (i+138)+2*z (i+173))

def second (z : ℕ → ℝ) (i j : ℕ) :=
  pair z i j 126 (z (i+147)+z (j+25)*(z (i+148)+z (i+149)+z (i+150)))
    (z (i+151)+z (j+25)*(z (i+152)+z (i+153)+z (i+154)))

def third (z : ℕ → ℝ) (i j : ℕ) :=
  pair z i j 128 (z (i+158)+z (j+25)*(z (i+159)+z (i+160)+z (i+161)))
    (z (i+162)+z (j+25)*(z (i+163)+z (i+164)+z (i+165)))

def paid (z : ℕ → ℝ) (i j : ℕ) :=
  3/4*first z i j + 3/2*second z i j + 1/2*third z i j

def W (α g r v x n m w : ℝ) :=
  3/4*tangent g r v*((v+(x-n)+α*n)*(x-m)+2*(v+(x-n)+2*α*n)*w+
    2/3*(v+α*(x-n))*(m-w))

end Slot

end
end HP3D.Profile.Compact
