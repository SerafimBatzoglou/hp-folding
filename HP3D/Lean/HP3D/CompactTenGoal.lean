module

public import HP3D.CompactThree

/-! Reduction of the match comparison to the range below 163 per thousand. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Ten
open Local.Batch.Quotient (observe)

theorem cover {x μ R n m u w d : ℝ}
    (x0 : 0 ≤ x) (u0 : 0 ≤ u) (w0 : 0 ≤ w)
    (un : u ≤ n) (wm : w ≤ m) (nx : n ≤ x) (mx : m ≤ x) (d0 : 0 < d)
    (a : d ≤ x*μ) (b : d ≤ x*(9/4*(μ-R))) (c : d ≤ x*x*factor μ R) :
    d ≤ gain μ R x n m u w := by
  have xp : 0 < x := lt_of_le_of_ne x0 (fun z => by rw [← z,zero_mul] at a; linarith only [a,d0])
  have i := mul_le_mul_of_nonneg_right a (show 0 ≤ x*(n-u+(m-w)) from
    mul_nonneg x0 (add_nonneg (sub_nonneg.mpr un) (sub_nonneg.mpr wm)))
  have j := mul_le_mul_of_nonneg_right b (show 0 ≤ x*(2*x-n-m) from
    mul_nonneg x0 (by linarith only [nx,mx]))
  have k := mul_le_mul_of_nonneg_right c (mul_nonneg u0 w0)
  have l := mul_nonneg d0.le (mul_nonneg (sub_nonneg.mpr (un.trans nx))
    (sub_nonneg.mpr (wm.trans mx)))
  apply le_of_mul_le_mul_left _ (mul_pos xp xp)
  unfold gain
  linarith only [i,j,k,l]

theorem cutoff {p : ArcId → ℝ} (h : Flow p)
    (s : (observe (col p)).offer 1 < (observe (col p)).target)
    (a : (observe (col p)).offer 2 < (observe (col p)).target)
    (v : 163/1000 ≤ col p 4) :
    (observe (col p)).target ≤ score (col p) := by
  by_contra! bad
  let z := observe (col p)
  have r : Range z := h.range
  have t : 0 < 9*z.x*(z.G+z.v)-z.base := sub_pos.mpr
    ((le_add_of_nonneg_right (div_nonneg (Credits.savings_nonneg h) (by norm_num))).trans_lt
      (Credits.short h bad))
  have b := bounds r.nonneg (by linarith only [r.longs] : 0 ≤ z.G-z.x-z.v)
    (sub_nonneg.mpr r.supply) (by linarith only [r.starts])
    (by linarith only [r.blocks]) (by linarith only [r.used])
    (sub_nonneg.mpr s.le) (sub_nonneg.mpr a.le) (sub_nonneg.mpr v)
  obtain ⟨i,j,_⟩ := Run.recovered h
  obtain ⟨u,w,_⟩ := Run.identities h
  have n : col p 29 ≤ col p 1 := by linarith only [u,(h.unit 26).1]
  have m : col p 315 ≤ col p 1 := by linarith only [w,(h.unit 312).1]
  have good := cover (R:=z.R) (μ:=z.G+z.v) r.nonneg (h.unit 61).1 (h.unit 347).1
    (sub_nonneg.mp i) (sub_nonneg.mp j) n m t b.1 b.2.1 b.2.2
  exact (not_lt_of_ge (sub_le_iff_le_add'.mp good)) (short h bad)

end Ten

end
end HP3D.Profile.Compact
