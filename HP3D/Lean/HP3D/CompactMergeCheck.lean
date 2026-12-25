module

public import HP3D.CompactMergeData

/-! The complete 12-variable MERGE_CUBIC certificate, with 96 bits per ordered coefficient. -/
@[expose] public section
namespace HP3D.Profile.Compact.Merge
open HP3D.Wide.Tensor

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem checked : certify 95 12 main prices weights := by decide +kernel

theorem nonnegative {q : ℕ → ℝ} (nn : ∀ i, 0 ≤ q i)
    (valid : ∀ i, 0 ≤ Wide.Tensor.value 12 q (prices i)) : 0 ≤ polynomial 12 q main :=
  verified checked nn valid

end HP3D.Profile.Compact.Merge
