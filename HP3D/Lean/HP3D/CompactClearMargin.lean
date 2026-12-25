module

public import HP3D.CompactClearLower

/-! An independent replacement for offer 32 above the lower gap intervals. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Clear

open Local.Batch.Quotient (observe)

variable {μ R x v n m u w : ℝ}

theorem one (n0 : 0 ≤ n) (m0 : 0 ≤ m) (u0 : 0 ≤ u) (w0 : 0 ≤ w)
    (nx : n ≤ x) (r : 0 ≤ R) (space : 2/3 ≤ 1-μ-R) (cost : μ+2*x ≤ 9/4*(μ-R))
    (d : R ≤ μ) :
    (μ+2*x)*(x-n)+2*m*n+3/2*x*w ≤ Cubic.side μ R x n m u w := by
  have p : 0 ≤ x-n := sub_nonneg.mpr nx
  have a := mul_le_mul_of_nonneg_left cost p
  have b := mul_le_mul_of_nonneg_right (show 2/3 ≤ 1-μ by linarith only [r,space]) w0
  have c := mul_le_mul_of_nonneg_left b p
  have e : 0 ≤ (μ-R)*(n*m+u*w) :=
    mul_nonneg (sub_nonneg.mpr d) (add_nonneg (mul_nonneg n0 m0) (mul_nonneg u0 w0))
  have f := mul_le_mul_of_nonneg_right space m0
  have g := mul_le_mul (add_le_add f b) (show 3*n ≤ 153/50*n+u by linarith only [n0,u0])
    (by positivity) (by linarith only [f,b,m0,w0])
  unfold Cubic.side
  linarith only [a,c,e,g,mul_nonneg n0 w0]

theorem quadratic (x : ℝ) (l : n ≤ 2*m) (r : m ≤ 2*n) :
    23/8*x^2 ≤ 2*x*(2*x-n-m)+4*n*m := by
  have d := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)
  linarith only [d,sq_nonneg (n+m-9/8*x)]

theorem both_gain (n0 : 0 ≤ n) (m0 : 0 ≤ m) (u0 : 0 ≤ u) (w0 : 0 ≤ w)
    (nx : n ≤ x) (mx : m ≤ x) (r : 0 ≤ R) (space : 2/3 ≤ 1-μ-R)
    (cost : μ+2*x ≤ 9/4*(μ-R)) (d : R ≤ μ)
    (uv : u ≤ v) (wv : w ≤ v) (cap : 3/2*x ≤ μ)
    (l : n ≤ 2*m) (q : m ≤ 2*n) :
    2*μ*(x-v)+23/8*x^2+3*x*v ≤ Cubic.gain μ R x n m u w := by
  have a := one n0 m0 u0 w0 nx r space cost d
  have b := one m0 n0 w0 u0 mx r space cost d
  have c := mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr (add_le_add uv wv))
  unfold Cubic.gain
  linarith only [a,b,c,quadratic x l q]

theorem margin {z : Stats} (r : Range z) (a : z.Region)
    (g : 204/1000 ≤ z.G) (v : z.v ≤ 1/20)
    (short : z.offer 9 < z.target) (hit : z.target ≤ z.offer 32) :
    (7*z.x+2*z.v)*(z.G+z.v) ≤ z.base + 23/8*z.x^2+3*z.x*z.v := by
  have t := mul_nonneg (sub_nonneg.mpr (show 7*z.x+2*z.v ≤ 464/1000 by
    linarith only [a.upper,v])) (sub_nonneg.mpr g)
  have k := mul_le_mul_of_nonneg_right (show 4*z.x+2*z.v ≤ 308/1000 by
    linarith only [a.upper,v]) r.matched
  simp only [Stats.offer,Stats.returnPrice,Stats.target,Stats.U] at short hit
  unfold Stats.base Stats.target Stats.U
  linarith only [short,hit,g,r.supply,t,k,sq_nonneg (z.x-51/1000)]

end Clear

end
end HP3D.Profile.Compact
