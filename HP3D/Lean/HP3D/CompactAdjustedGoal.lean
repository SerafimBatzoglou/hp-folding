module

public import HP3D.CompactAdjustedPrices

/-! A short replacement for offer 32 throughout the higher match intervals. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Adjusted
open Local.Batch.Quotient (observe)

theorem comparison {z : Stats} (r : Range z) (a : z.Region) (hit : z.target ≤ z.offer 32)
    (v : 1/20 ≤ z.v) (t : z.v ≤ 1/8)
    {n m u w : ℝ} (u0 : 0 ≤ u) (w0 : 0 ≤ w) (un : u ≤ n) (wm : w ≤ m)
    (nx : n ≤ z.x) (mx : m ≤ z.x) (l : n ≤ 2*m) (q : m ≤ 2*n) :
    9*z.x*(z.G+z.v)-z.base ≤ Cubic.gain (z.G+z.v) z.R z.x n m u w := by
  have s : 0 ≤ z.base - 76/1000000-777/1000*(z.x+z.v) := by linarith only [a.surplus]
  have p : 0 < z.x := by linarith only [a.lower]
  obtain ⟨A,B,C,D,E,F⟩ := bounds r.nonneg (sub_nonneg.mpr r.supply)
    (by linarith only [r.blocks]) (sub_nonneg.mpr v) s (sub_nonneg.mpr t) (sub_nonneg.mpr hit)
  exact (cover p u0 w0 un wm nx mx A B C D E F).trans (valid l q _ _ _ _)

theorem high {p : ArcId → ℝ} (h : Flow p) (a : (observe (col p)).Region)
    (hit : (observe (col p)).target ≤ (observe (col p)).offer 32)
    (v : 1/20 ≤ col p 4) (t : col p 4 ≤ 1/8) :
    (observe (col p)).target ≤ score (col p) := by
  obtain ⟨i,j,_⟩ := Run.recovered h
  obtain ⟨u,w,_⟩ := Run.identities h
  have n : col p 29 ≤ col p 1 := by linarith only [u,(h.unit 26).1]
  have m : col p 315 ≤ col p 1 := by linarith only [w,(h.unit 312).1]
  have good := comparison h.range a hit v t (h.unit 61).1 (h.unit 347).1
    (sub_nonneg.mp i) (sub_nonneg.mp j) n m (Merge.forward h).twice (Merge.reverse h).twice
  have cap : 500*col p 1 ≤ 73 := by
    have e : col p 1 < 52/1000 := a.upper
    linarith only [e]
  by_contra! bad
  exact (not_lt_of_ge (sub_le_iff_le_add'.mp good)) (Cubic.short h cap bad)

open Runs.Strip.Detour.Library

def Original (z : Stats) := ∀ i ∈ offers, z.offer i < z.target

theorem original {z : Stats} (d : DomainLeft z) (q : z.offer 32 < z.target) : Original z := by
  intro i hi
  rw [← full_set] at hi
  rcases mem_insert.mp hi with rfl|hi
  · exact q
  exact d.miss i hi

structure Interior (z : Stats) : Prop where
  short : Original z
  lower : 164/1000 < z.G
  upper : z.G < 612/1000

theorem interior {z : Stats} (d : DomainLeft z) (q : z.offer 32 < z.target) (b : 0 < z.low) :
    Interior z := by
  unfold Stats.low at b
  exact ⟨original d q,by linarith only [b,d.counts.matched],
    by linarith only [d.ceiling,d.counts.matched]⟩

def Remaining := ∀ p : ArcId → ℝ, Flow p → DomainLeft (observe (col p)) →
  col p 4 < 1/8 → (col p 4 < 1/20 ∨ Interior (observe (col p))) →
  (observe (col p)).target ≤ score (col p)

theorem residual (r : Remaining) : Merge.Remaining := by
  intro p h z t
  rcases lt_or_ge (col p 4) (1/20) with v|v
  · exact r p h z t (.inl v)
  rcases z.split with ⟨q,b⟩|⟨q,b⟩
  · exact r p h z t (.inr (interior z q b))
  exact high h b q v t.le

theorem after_adjustment (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) (r : Remaining) : ThreeQuarters :=
  Merge.after_merge s p w (residual r)

end Adjusted

end
end HP3D.Profile.Compact
