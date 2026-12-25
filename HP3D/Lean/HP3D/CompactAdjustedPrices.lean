module

public import HP3D.CompactAdjusted

/-! Six corner comparisons when the original offer 32 would have sufficed. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Adjusted

set_option maxHeartbeats 22000000 in
theorem bounds {x g r v : ℝ}
    (a1 : 0 ≤ x)
    (a2 : 0 ≤ 2*r-v)
    (a3 : 0 ≤ g-r-x)
    (a4 : 0 ≤ v-1/20)
    (a5 : 0 ≤ 7/2+g-(3*((29380-2926*g-4338*r-4464*(x+v))/5876)/4 + 1/100000)
      -76/1000000-777/1000*(x+v))
    (a6 : 0 ≤ 1/8-v)
    (a7 : 0 ≤ 3*(5-g/2-3*(r+x+v)/4)/4 + 14/5*(51/1000-x) -
      (3*((29380-2926*g-4338*r-4464*(x+v))/5876)/4 + 1/100000)) :
    let μ := g+v
    let d := 9*x*μ-(7/2+g-(3*((29380-2926*g-4338*r-4464*(x+v))/5876)/4 + 1/100000))
    d ≤ credit μ r x 0 0 0 0 ∧ d ≤ credit μ r x 0 x 0 0 ∧
    d ≤ credit μ r x 0 x 0 x ∧ d ≤ credit μ r x x x 0 0 ∧
    d ≤ credit μ r x x x 0 x ∧ d ≤ credit μ r x x x x x := by
  dsimp only [credit,penalty,Cubic.gain,Cubic.side]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [
      a4,
      a5,
      a7,
      mul_nonneg a1 a3,
      mul_nonneg a1 a7,
      mul_nonneg a2 a4,
      mul_nonneg a2 a5,
      mul_nonneg a2 a7,
      mul_nonneg a3 a3,
      mul_nonneg a4 a6,
      mul_nonneg a4 a7,
      mul_nonneg a5 a5,
      mul_nonneg a5 a6,
      mul_nonneg a5 a7]
  · linarith only [
      a2,
      a4,
      a5,
      a7,
      mul_nonneg a1 a2,
      mul_nonneg a1 a7,
      mul_nonneg a2 a4,
      mul_nonneg a2 a5,
      mul_nonneg a4 a6,
      mul_nonneg a4 a7,
      mul_nonneg a5 a5,
      mul_nonneg a5 a6,
      mul_nonneg a5 a7]
  · linarith only [
      a2,
      a4,
      a5,
      a7,
      mul_nonneg a2 a3,
      mul_nonneg a2 a4,
      mul_nonneg a2 a5,
      mul_nonneg a3 a7,
      mul_nonneg a4 a6,
      mul_nonneg a4 a7,
      mul_nonneg a5 a5,
      mul_nonneg a5 a6,
      mul_nonneg a5 a7,
      mul_nonneg a7 a7,
      mul_nonneg a1 (mul_nonneg a2 a5),
      mul_nonneg a1 (mul_nonneg a5 a5),
      mul_nonneg a1 (mul_nonneg a5 a7),
      mul_nonneg a2 (mul_nonneg a2 a2),
      mul_nonneg a2 (mul_nonneg a2 a6),
      mul_nonneg a2 (mul_nonneg a2 a7),
      mul_nonneg a2 (mul_nonneg a3 a3),
      mul_nonneg a2 (mul_nonneg a4 a4),
      mul_nonneg a2 (mul_nonneg a4 a5),
      mul_nonneg a2 (mul_nonneg a6 a7),
      mul_nonneg a2 (mul_nonneg a7 a7),
      mul_nonneg a3 (mul_nonneg a3 a5),
      mul_nonneg a3 (mul_nonneg a4 a6),
      mul_nonneg a3 (mul_nonneg a4 a7),
      mul_nonneg a4 (mul_nonneg a4 a6),
      mul_nonneg a4 (mul_nonneg a4 a7),
      mul_nonneg a4 (mul_nonneg a5 a5),
      mul_nonneg a5 (mul_nonneg a5 a7),
      mul_nonneg a6 (mul_nonneg a7 a7),
      mul_nonneg a7 (mul_nonneg a7 a7)]
  · linarith only [
      a2,
      a4,
      a5,
      a7,
      mul_nonneg a1 a2,
      mul_nonneg a2 a3,
      mul_nonneg a2 a4,
      mul_nonneg a2 a5,
      mul_nonneg a4 a6,
      mul_nonneg a4 a7,
      mul_nonneg a5 a5,
      mul_nonneg a5 a6,
      mul_nonneg a5 a7,
      mul_nonneg a7 a7,
      mul_nonneg a1 (mul_nonneg a2 a2),
      mul_nonneg a1 (mul_nonneg a2 a5),
      mul_nonneg a1 (mul_nonneg a2 a7),
      mul_nonneg a1 (mul_nonneg a5 a5),
      mul_nonneg a1 (mul_nonneg a5 a7),
      mul_nonneg a2 (mul_nonneg a2 a2),
      mul_nonneg a2 (mul_nonneg a2 a6),
      mul_nonneg a2 (mul_nonneg a3 a3),
      mul_nonneg a2 (mul_nonneg a4 a4),
      mul_nonneg a2 (mul_nonneg a5 a6),
      mul_nonneg a2 (mul_nonneg a6 a7),
      mul_nonneg a3 (mul_nonneg a3 a5),
      mul_nonneg a3 (mul_nonneg a7 a7),
      mul_nonneg a4 (mul_nonneg a4 a5),
      mul_nonneg a4 (mul_nonneg a4 a6),
      mul_nonneg a4 (mul_nonneg a4 a7),
      mul_nonneg a4 (mul_nonneg a5 a5),
      mul_nonneg a5 (mul_nonneg a5 a7),
      mul_nonneg a5 (mul_nonneg a6 a7),
      mul_nonneg a6 (mul_nonneg a7 a7)]
  · linarith only [
      a2,
      a4,
      a5,
      a7,
      mul_nonneg a1 a2,
      mul_nonneg a2 a3,
      mul_nonneg a2 a4,
      mul_nonneg a2 a5,
      mul_nonneg a4 a6,
      mul_nonneg a4 a7,
      mul_nonneg a5 a5,
      mul_nonneg a5 a6,
      mul_nonneg a5 a7,
      mul_nonneg a7 a7,
      mul_nonneg a1 (mul_nonneg a2 a2),
      mul_nonneg a1 (mul_nonneg a2 a5),
      mul_nonneg a1 (mul_nonneg a2 a7),
      mul_nonneg a1 (mul_nonneg a5 a5),
      mul_nonneg a1 (mul_nonneg a5 a7),
      mul_nonneg a2 (mul_nonneg a2 a2),
      mul_nonneg a2 (mul_nonneg a2 a6),
      mul_nonneg a2 (mul_nonneg a3 a3),
      mul_nonneg a2 (mul_nonneg a4 a4),
      mul_nonneg a2 (mul_nonneg a5 a6),
      mul_nonneg a2 (mul_nonneg a6 a7),
      mul_nonneg a3 (mul_nonneg a3 a5),
      mul_nonneg a3 (mul_nonneg a7 a7),
      mul_nonneg a4 (mul_nonneg a4 a5),
      mul_nonneg a4 (mul_nonneg a4 a6),
      mul_nonneg a4 (mul_nonneg a4 a7),
      mul_nonneg a4 (mul_nonneg a5 a5),
      mul_nonneg a5 (mul_nonneg a5 a7),
      mul_nonneg a5 (mul_nonneg a6 a7),
      mul_nonneg a6 (mul_nonneg a7 a7)]
  · linarith only [
      a2,
      a4,
      a5,
      a7,
      mul_nonneg a1 a2,
      mul_nonneg a2 a3,
      mul_nonneg a2 a4,
      mul_nonneg a2 a5,
      mul_nonneg a4 a6,
      mul_nonneg a4 a7,
      mul_nonneg a5 a5,
      mul_nonneg a5 a6,
      mul_nonneg a5 a7,
      mul_nonneg a7 a7,
      mul_nonneg a1 (mul_nonneg a2 a2),
      mul_nonneg a1 (mul_nonneg a2 a5),
      mul_nonneg a1 (mul_nonneg a2 a7),
      mul_nonneg a1 (mul_nonneg a5 a5),
      mul_nonneg a1 (mul_nonneg a5 a7),
      mul_nonneg a2 (mul_nonneg a2 a2),
      mul_nonneg a2 (mul_nonneg a2 a6),
      mul_nonneg a2 (mul_nonneg a3 a3),
      mul_nonneg a2 (mul_nonneg a4 a4),
      mul_nonneg a2 (mul_nonneg a5 a6),
      mul_nonneg a2 (mul_nonneg a6 a7),
      mul_nonneg a3 (mul_nonneg a3 a5),
      mul_nonneg a3 (mul_nonneg a7 a7),
      mul_nonneg a4 (mul_nonneg a4 a5),
      mul_nonneg a4 (mul_nonneg a4 a6),
      mul_nonneg a4 (mul_nonneg a4 a7),
      mul_nonneg a4 (mul_nonneg a5 a5),
      mul_nonneg a5 (mul_nonneg a5 a7),
      mul_nonneg a5 (mul_nonneg a6 a7),
      mul_nonneg a6 (mul_nonneg a7 a7)]

end Adjusted

end
end HP3D.Profile.Compact
