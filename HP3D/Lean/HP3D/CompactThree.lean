module

public import HP3D.CompactTenBound

/-! Three exact polynomial bounds without a search oracle. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Ten

set_option maxHeartbeats 9000000 in
theorem bounds {x g r v : ℝ}
    (a1 : 0 ≤ x) (a2 : 0 ≤ g-x-v) (a3 : 0 ≤ 2*r-v)
    (a4 : 0 ≤ 1-g-r) (a5 : 0 ≤ g-r-x) (a6 : 0 ≤ 1-g-v)
    (a7 : 0 ≤ 3*((29380-2926*g-4338*r-4464*(x+v))/5876)/4 + 1/100000 -
      (744-138*g-145*r)/200)
    (a8 : 0 ≤ 3*((29380-2926*g-4338*r-4464*(x+v))/5876)/4 + 1/100000 -
      (720-75*g-112*r)/200)
    (a9 : 0 ≤ v-163/1000) :
    let μ := g+v
    let d := 9*x*μ-(7/2+g-(3*((29380-2926*g-4338*r-4464*(x+v))/5876)/4 + 1/100000))
    d ≤ x*μ ∧ d ≤ x*(9/4*(μ-r)) ∧ d ≤ x*x*factor μ r := by
  dsimp only [factor]
  refine ⟨?_,?_,?_⟩
  · linarith only [
      a3,
      a7,
      a8,
      a9,
      mul_nonneg a1 a8,
      mul_nonneg a2 a8,
      mul_nonneg a3 a6,
      mul_nonneg a5 a9,
      mul_nonneg a6 a7,
      mul_nonneg a7 a9,
      mul_nonneg a8 a9,
      mul_nonneg a9 a9]
  · linarith only [
      a5,
      a7,
      a8,
      a9,
      mul_nonneg a1 a8,
      mul_nonneg a2 a5,
      mul_nonneg a2 a8,
      mul_nonneg a3 a8,
      mul_nonneg a4 a7,
      mul_nonneg a5 a7,
      mul_nonneg a5 a9,
      mul_nonneg a7 a9,
      mul_nonneg a8 a9,
      mul_nonneg a9 a9]
  · linarith only [
      a3,
      a7,
      a8,
      a9,
      mul_nonneg a1 a8,
      mul_nonneg a2 a8,
      mul_nonneg a3 a6,
      mul_nonneg a3 a8,
      mul_nonneg a5 a7,
      mul_nonneg a5 a9,
      mul_nonneg a6 a7,
      mul_nonneg a7 a9,
      mul_nonneg a8 a9,
      mul_nonneg a9 a9,
      mul_nonneg a1 (mul_nonneg a1 a8),
      mul_nonneg a1 (mul_nonneg a2 a8),
      mul_nonneg a1 (mul_nonneg a3 a6),
      mul_nonneg a1 (mul_nonneg a3 a8),
      mul_nonneg a1 (mul_nonneg a5 a9),
      mul_nonneg a1 (mul_nonneg a6 a7),
      mul_nonneg a1 (mul_nonneg a7 a9),
      mul_nonneg a1 (mul_nonneg a9 a9),
      mul_nonneg a3 (mul_nonneg a3 a4),
      mul_nonneg a3 (mul_nonneg a3 a5),
      mul_nonneg a3 (mul_nonneg a3 a8),
      mul_nonneg a3 (mul_nonneg a3 a9),
      mul_nonneg a3 (mul_nonneg a6 a7),
      mul_nonneg a3 (mul_nonneg a7 a9),
      mul_nonneg a3 (mul_nonneg a8 a9),
      mul_nonneg a4 (mul_nonneg a8 a8),
      mul_nonneg a8 (mul_nonneg a8 a8),
      mul_nonneg a8 (mul_nonneg a8 a9)]

end Ten

end
end HP3D.Profile.Compact
