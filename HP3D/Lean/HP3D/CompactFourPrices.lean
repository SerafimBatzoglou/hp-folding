module

public import HP3D.CompactCorners

/-! Nonnegative products of up to three forms certify four of the six extremal polynomials. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Cubic

set_option maxHeartbeats 16000000 in
theorem bounds {x g r v : ℝ}
    (a1 : 0 ≤ x) (a2 : 0 ≤ g-x-v) (a3 : 0 ≤ 2*r-v)
    (a4 : 0 ≤ 1-g-r) (a5 : 0 ≤ g-r-x) (a6 : 0 ≤ 1-g-v)
    (a7 : 0 ≤ 3*((29380-2926*g-4338*r-4464*(x+v))/5876)/4 + 1/100000 -
      (744-138*g-145*r)/200)
    (a8 : 0 ≤ 3*((29380-2926*g-4338*r-4464*(x+v))/5876)/4 + 1/100000 -
      (720-75*g-112*r)/200)
    (a9 : 0 ≤ v-7/50) :
    let μ := g+v
    let d := 9*x*μ-(7/2+g-(3*((29380-2926*g-4338*r-4464*(x+v))/5876)/4 + 1/100000))
    d ≤ gain μ r x x x 0 0 ∧ d ≤ gain μ r x 0 x 0 x ∧
    d ≤ gain μ r x x x 0 x ∧ d ≤ gain μ r x x x x x := by
  dsimp only [gain,side]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [
      a3,
      a8,
      a9,
      mul_nonneg a1 a7,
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
      mul_nonneg a1 (mul_nonneg a3 a9),
      mul_nonneg a1 (mul_nonneg a6 a7),
      mul_nonneg a1 (mul_nonneg a7 a9),
      mul_nonneg a1 (mul_nonneg a9 a9),
      mul_nonneg a2 (mul_nonneg a2 a8),
      mul_nonneg a2 (mul_nonneg a3 a6),
      mul_nonneg a2 (mul_nonneg a4 a7),
      mul_nonneg a3 (mul_nonneg a3 a4),
      mul_nonneg a3 (mul_nonneg a3 a5),
      mul_nonneg a3 (mul_nonneg a3 a8),
      mul_nonneg a3 (mul_nonneg a3 a9),
      mul_nonneg a3 (mul_nonneg a8 a9),
      mul_nonneg a4 (mul_nonneg a8 a8),
      mul_nonneg a7 (mul_nonneg a7 a9),
      mul_nonneg a8 (mul_nonneg a8 a8),
      mul_nonneg a8 (mul_nonneg a8 a9)]
  · linarith only [
      a5,
      a7,
      a8,
      a9,
      mul_nonneg a1 a8,
      mul_nonneg a2 a8,
      mul_nonneg a3 a8,
      mul_nonneg a4 a7,
      mul_nonneg a5 a5,
      mul_nonneg a5 a7,
      mul_nonneg a5 a9,
      mul_nonneg a7 a9,
      mul_nonneg a8 a9,
      mul_nonneg a9 a9,
      mul_nonneg a1 (mul_nonneg a1 a8),
      mul_nonneg a1 (mul_nonneg a2 a8),
      mul_nonneg a1 (mul_nonneg a3 a8),
      mul_nonneg a1 (mul_nonneg a4 a7),
      mul_nonneg a1 (mul_nonneg a5 a5),
      mul_nonneg a1 (mul_nonneg a5 a9),
      mul_nonneg a1 (mul_nonneg a7 a9),
      mul_nonneg a1 (mul_nonneg a9 a9),
      mul_nonneg a3 (mul_nonneg a4 a5),
      mul_nonneg a3 (mul_nonneg a4 a7),
      mul_nonneg a3 (mul_nonneg a5 a5),
      mul_nonneg a3 (mul_nonneg a5 a8),
      mul_nonneg a3 (mul_nonneg a5 a9),
      mul_nonneg a3 (mul_nonneg a7 a9),
      mul_nonneg a3 (mul_nonneg a8 a9),
      mul_nonneg a4 (mul_nonneg a8 a8),
      mul_nonneg a8 (mul_nonneg a8 a8),
      mul_nonneg a8 (mul_nonneg a8 a9)]
  · linarith only [
      a3,
      a8,
      a9,
      mul_nonneg a1 a7,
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
      mul_nonneg a1 (mul_nonneg a3 a9),
      mul_nonneg a1 (mul_nonneg a6 a7),
      mul_nonneg a1 (mul_nonneg a7 a9),
      mul_nonneg a1 (mul_nonneg a9 a9),
      mul_nonneg a2 (mul_nonneg a3 a6),
      mul_nonneg a2 (mul_nonneg a4 a7),
      mul_nonneg a3 (mul_nonneg a3 a4),
      mul_nonneg a3 (mul_nonneg a3 a5),
      mul_nonneg a3 (mul_nonneg a3 a8),
      mul_nonneg a3 (mul_nonneg a3 a9),
      mul_nonneg a3 (mul_nonneg a8 a9),
      mul_nonneg a4 (mul_nonneg a8 a8),
      mul_nonneg a6 (mul_nonneg a6 a8),
      mul_nonneg a7 (mul_nonneg a7 a9),
      mul_nonneg a8 (mul_nonneg a8 a8),
      mul_nonneg a8 (mul_nonneg a8 a9)]
  · linarith only [
      mul_nonneg a1 a3,
      mul_nonneg a2 a8,
      mul_nonneg a3 a5,
      mul_nonneg a3 a6,
      mul_nonneg a3 a8,
      mul_nonneg a4 a9,
      mul_nonneg a5 a8,
      mul_nonneg a5 a9,
      mul_nonneg a6 a7,
      mul_nonneg a7 a9,
      mul_nonneg a9 a9,
      mul_nonneg a1 (mul_nonneg a1 a8),
      mul_nonneg a1 (mul_nonneg a2 a8),
      mul_nonneg a1 (mul_nonneg a2 a9),
      mul_nonneg a1 (mul_nonneg a3 a3),
      mul_nonneg a1 (mul_nonneg a3 a6),
      mul_nonneg a1 (mul_nonneg a3 a8),
      mul_nonneg a1 (mul_nonneg a3 a9),
      mul_nonneg a1 (mul_nonneg a8 a9),
      mul_nonneg a1 (mul_nonneg a9 a9),
      mul_nonneg a2 (mul_nonneg a2 a8),
      mul_nonneg a2 (mul_nonneg a2 a9),
      mul_nonneg a2 (mul_nonneg a3 a3),
      mul_nonneg a2 (mul_nonneg a7 a7),
      mul_nonneg a2 (mul_nonneg a7 a8),
      mul_nonneg a3 (mul_nonneg a3 a5),
      mul_nonneg a3 (mul_nonneg a3 a6),
      mul_nonneg a4 (mul_nonneg a5 a7),
      mul_nonneg a4 (mul_nonneg a5 a9),
      mul_nonneg a4 (mul_nonneg a8 a9),
      mul_nonneg a4 (mul_nonneg a9 a9),
      mul_nonneg a5 (mul_nonneg a5 a7),
      mul_nonneg a6 (mul_nonneg a7 a8),
      mul_nonneg a8 (mul_nonneg a8 a9)]

end Cubic

end
end HP3D.Profile.Compact
