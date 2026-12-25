module

public import HP3D.CompactPrices

/-! Bound the loss on every circulation by the original transverse price, and retain 312 explicitly priced savings. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

open Local.Batch.Quotient (observe)

namespace Prices

variable {p : ArcId → ℝ} (h : Flow p)
include h

theorem limits :
    col p 24 ≤ col p 1 ∧ col p 28 ≤ col p 1 ∧
    col p 310 ≤ col p 1 ∧ col p 314 ≤ col p 1 ∧
    col p 25 ≤ col p 2 + col p 4 ∧ col p 311 ≤ col p 2 + col p 4 := by
  obtain ⟨a,b,c,d,e,f⟩ := checked
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have t := Dual.Bound.sound a h
    norm_num [p24,Dual.amount] at t
    linarith only [t]
  · have t := Dual.Bound.sound b h
    norm_num [p28,Dual.amount] at t
    linarith only [t]
  · have t := Dual.Bound.sound c h
    norm_num [p310,Dual.amount] at t
    linarith only [t]
  · have t := Dual.Bound.sound d h
    norm_num [p314,Dual.amount] at t
    linarith only [t]
  · have t := Dual.Bound.sound e h
    norm_num [p25,Dual.amount] at t
    linarith only [t]
  · have t := Dual.Bound.sound f h
    norm_num [p311,Dual.amount] at t
    linarith only [t]

theorem transverse :
    Credits.loss (col p) ≤ 9 * col p 1 * (col p 2 + col p 4) := by
  obtain ⟨a,b,c,d,e,f⟩ := limits h
  have x := (h.unit 1).1
  have y := add_nonneg (h.unit 2).1 (h.unit 4).1
  have u := mul_le_mul a f (h.unit 311).1 x
  have v := mul_le_mul b f (h.unit 311).1 x
  have w := mul_le_mul e c (h.unit 310).1 y
  have t := mul_le_mul e d (h.unit 314).1 y
  unfold Credits.loss
  linarith only [u,v,w,t]

end Prices

namespace Credits

variable {p : ArcId → ℝ} (h : Flow p)
include h

theorem savings_nonneg : 0 ≤ sum (col p) savings := by
  apply List.sum_nonneg
  intro u hu
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp hu
  exact positive h a m

theorem transverse :
    7/2 + col p 2 - 9 * col p 1 * (col p 2 + col p 4) +
      sum (col p) savings / 16 ≤ score (col p) := by
  linarith only [lower h,Prices.transverse h]

set_option maxRecDepth 8000 in
theorem short (d : score (col p) < (observe (col p)).target) :
    (observe (col p)).base + sum (col p) savings / 16 <
      9 * col p 1 * (col p 2 + col p 4) := by
  have shift (a b c d : ℝ) (e : a-b+c < d) : a-d+c < b := by linarith
  exact shift (7/2+col p 2) (9*col p 1*(col p 2+col p 4)) (sum (col p) savings / 16)
    (observe (col p)).target (lt_of_le_of_lt (transverse h) d)

end Credits

end
end HP3D.Profile.Compact
