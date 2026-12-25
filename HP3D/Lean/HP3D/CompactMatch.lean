module

public import HP3D.CompactDomain

/-! Two strip constraints and the transverse loss exclude at least 178 matches per thousand. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
open Local.Batch.Quotient (observe)

structure Range (z : Stats) : Prop where
  nonneg : 0 ≤ z.x
  matched : 0 ≤ z.v
  longs : z.x + z.v ≤ z.G
  blocks : z.x + z.R ≤ z.G
  starts : z.G + z.R ≤ 1
  supply : z.v ≤ 2*z.R
  used : z.G + z.v ≤ 1

theorem Flow.range {p : ArcId → ℝ} (h : Flow p) : Range (observe (col p)) := by
  obtain ⟨a,b,c,d,e⟩ := Domain.checked
  refine ⟨(h.unit 1).1,(h.unit 4).1,?_,?_,?_,?_,?_⟩
  · have t := Dual.Bound.sound a h
    norm_num [Domain.longs,Dual.amount] at t
    simp only [observe]
    linarith only [t]
  · have t := Dual.Bound.sound b h
    norm_num [Domain.blocks,Dual.amount] at t
    simp only [observe]
    linarith only [t]
  · have t := Dual.Bound.sound c h
    norm_num [Domain.starts,Dual.amount] at t
    simp only [observe]
    linarith only [t,(h.unit 0).2]
  · have t := Dual.Bound.sound d h
    norm_num [Domain.supply,Dual.amount] at t
    simp only [observe]
    linarith only [t]
  · have t := Dual.Bound.sound e h
    norm_num [Domain.used,Dual.amount] at t
    simp only [observe]
    linarith only [t,(h.unit 0).2]

namespace Range
variable {z : Stats} (h : Range z)
include h

theorem long_cap (p : z.offer 2 < z.target) : z.x + z.v < 271/1000 := by
  simp only [Stats.offer,Stats.target,Stats.U] at p
  linarith only [p,h.blocks,h.nonneg,h.starts]

theorem high (s : z.offer 1 < z.target) (p : z.offer 2 < z.target)
    (v : 178/1000 ≤ z.v) : 9*z.x*(z.G+z.v) ≤ z.base := by
  simp only [Stats.offer,Stats.target,Stats.U] at s p
  have x : z.x ≤ 92/1000 := by
    linarith only [p,v,h.blocks,h.starts]
  have m : 356/1000 ≤ z.G+z.v := by
    linarith only [h.longs,h.nonneg,v]
  have box := mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr m)
  unfold Stats.base Stats.target Stats.U
  linarith only [p,s,h.supply,v,box]

end Range

theorem high_match {p : ArcId → ℝ} (h : Flow p)
    (s : (observe (col p)).offer 1 < (observe (col p)).target)
    (a : (observe (col p)).offer 2 < (observe (col p)).target)
    (v : 178/1000 ≤ col p 4) :
    (observe (col p)).target ≤ score (col p) := by
  by_contra! e
  have b : 9*col p 1*(col p 2+col p 4) ≤ (observe (col p)).base := h.range.high s a v
  exact (not_lt_of_ge (le_add_of_le_of_nonneg b
    (div_nonneg (Credits.savings_nonneg h) (by norm_num)))) (Credits.short h e)

end
end HP3D.Profile.Compact
