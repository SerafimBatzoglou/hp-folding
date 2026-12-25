module

public import HP3D.CompactIntervalAApply

/-! Identify the actual polynomial for interval B with the two integer tables. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace IntervalB
open HP3D.Wide Slot
open Local.Batch.Quotient (observe)

set_option maxHeartbeats 18000000 in
theorem actual (z : ℕ → ℝ) :
    Tensor.polynomial 12 (coords z) purePart +
      Tensor.Mixed.polynomial 12 17 (coords z) (aux z) mixedPart =
    (scale:ℝ)*gap z (270/1000+1/10) (factor (400/1000)) := by
  simp only [Tensor.polynomial,Tensor.Mixed.polynomial,purePart,mixedPart,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Tensor.monomial,Tensor.Mixed.monomial,
    f33,f12,f34,f35,f36,f37,f38,f39,f4,f40,f41,f42,f43,f44,f45,f46,f47,f2,f48,f49,f50,f51,f52,f53,f54,f55,f56,f57,f58,f59,f60,f61,f62,f13,f63,f64,f65,f66,f67,f68,f69,f70,eval12,eval17]
  norm_num [coords,aux,Merge.loss,scale,gap,Run.discount,scan,side,W,tangent,
    factor,Stats.base,Stats.target,Stats.U,observe]
  ring

end IntervalB

end
end HP3D.Profile.Compact
