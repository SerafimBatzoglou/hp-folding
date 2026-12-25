module

public import HP3D.CompactFourPrices

/-! The two original strip prices suffice with the sheet whenever the matched rate is at least 7/50. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Cubic
open Local.Batch.Quotient (observe)

theorem compare {z : Stats} (r : Range z) (s : z.offer 1 < z.target)
    (a : z.offer 2 < z.target) (v : 7/50 ≤ z.v)
    {n m u w : ℝ} (u0 : 0 ≤ u) (w0 : 0 ≤ w) (un : u ≤ n) (wm : w ≤ m)
    (nx : n ≤ z.x) (mx : m ≤ z.x) (d0 : 0 < 9*z.x*(z.G+z.v)-z.base) :
    9*z.x*(z.G+z.v)-z.base ≤ gain (z.G+z.v) z.R z.x n m u w := by
  have h := bounds r.nonneg (by linarith only [r.longs] : 0 ≤ z.G-z.x-z.v)
    (sub_nonneg.mpr r.supply) (by linarith only [r.starts])
    (by linarith only [r.blocks]) (by linarith only [r.used])
    (sub_nonneg.mpr s.le) (sub_nonneg.mpr a.le) (sub_nonneg.mpr v)
  have c : 9*z.x*(z.G+z.v)-z.base ≤ gain (z.G+z.v) z.R z.x 0 z.x 0 z.x := h.2.1
  have xp : 0 < z.x := by
    by_contra! hn
    have e := le_antisymm hn r.nonneg
    rw [e] at c d0
    simp only [gain,side] at c
    linarith only [d0,c]
  refine cover xp u0 w0 un wm nx mx ?_ ?_ c h.1 h.2.2.1 h.2.2.2
  · have m : 0 ≤ z.G+z.v := by linarith only [r.longs,r.matched,r.nonneg]
    have f : (1-(z.G+z.v))*z.x ≤ z.G+z.v-z.R := by
      linarith only [mul_nonneg m xp.le,r.blocks,r.matched]
    unfold gain side at c ⊢
    linarith only [c,mul_le_mul_of_nonneg_left f xp.le]
  have m : 0 ≤ z.G+z.v := by linarith only [r.longs,r.matched,r.nonneg]
  have f : 9/4*(1-(z.G+z.v))*z.x ≤ z.G+z.v := by
    linarith only [mul_nonneg m xp.le,r.longs,v,r.long_cap a]
  unfold gain side at c ⊢
  linarith only [c,mul_le_mul_of_nonneg_left f xp.le]

theorem cutoff {p : ArcId → ℝ} (h : Flow p)
    (s : (observe (col p)).offer 1 < (observe (col p)).target)
    (a : (observe (col p)).offer 2 < (observe (col p)).target)
    (v : 7/50 ≤ col p 4) :
    (observe (col p)).target ≤ score (col p) := by
  by_contra! bad
  let z := observe (col p)
  have r : Range z := h.range
  have t : 0 < 9*z.x*(z.G+z.v)-z.base := sub_pos.mpr
    ((le_add_of_nonneg_right (div_nonneg (Credits.savings_nonneg h) (by norm_num))).trans_lt
      (Credits.short h bad))
  obtain ⟨i,j,_⟩ := Run.recovered h
  obtain ⟨u,w,_⟩ := Run.identities h
  have n : col p 29 ≤ col p 1 := by linarith only [u,(h.unit 26).1]
  have m : col p 315 ≤ col p 1 := by linarith only [w,(h.unit 312).1]
  have good := compare r s a v (h.unit 61).1 (h.unit 347).1
    (sub_nonneg.mp i) (sub_nonneg.mp j) n m t
  have cap : 500*z.x ≤ 73 := by linarith only [r.long_cap a,show 7/50 ≤ z.v from v]
  exact (not_lt_of_ge (sub_le_iff_le_add'.mp good)) (short h cap bad)

end Cubic

end
end HP3D.Profile.Compact
