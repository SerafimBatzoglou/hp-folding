module

public import HP3D.CompactIntervalCMain

/-! The actual three pairs of coefficient tests with their hypotheses on the coordinate maps. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

open HP3D.Wide

namespace IntervalA

theorem integrity : Vector.positive 78 grants ∧ Tensor.inRange 78 uses := by decide +kernel

theorem certificate {x y z : ℕ → ℝ}
    (nn : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (valid : ∀ i, 0 ≤ Tensor.value 12 x (prices i))
    (cost : ∀ i < 78, 0 ≤ Vector.amount z i SlotA.costs)
    (graph : ∀ i ∈ Vector.labels SlotA.costs,
      Tensor.value 12 x (left i) + Tensor.value 17 y (right i) = (denom:ℝ)*z i)
    (affine : ∀ i ∈ Vector.labels grants,
      0 ≤ Tensor.value 12 x (left i) + Tensor.value 17 y (right i)) :
    0 ≤ Tensor.polynomial 12 x purePart + Tensor.Mixed.polynomial 12 17 x y mixedPart :=
  Tensor.transfer (a:=Vector.rent left SlotA.costs grants) (b:=Vector.rent right SlotA.costs grants)
    (c:=fee) integrity.2 checkedMain checkedAux nn ny valid
    (Vector.total (Nat.cast_nonneg _) cost graph integrity.1 affine)

end IntervalA

namespace IntervalB

theorem integrity : Vector.positive 78 grants ∧ Tensor.inRange 78 uses := by decide +kernel

theorem certificate {x y z : ℕ → ℝ}
    (nn : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (valid : ∀ i, 0 ≤ Tensor.value 12 x (prices i))
    (cost : ∀ i < 78, 0 ≤ Vector.amount z i SlotB.costs)
    (graph : ∀ i ∈ Vector.labels SlotB.costs,
      Tensor.value 12 x (left i) + Tensor.value 17 y (right i) = (denom:ℝ)*z i)
    (affine : ∀ i ∈ Vector.labels grants,
      0 ≤ Tensor.value 12 x (left i) + Tensor.value 17 y (right i)) :
    0 ≤ Tensor.polynomial 12 x purePart + Tensor.Mixed.polynomial 12 17 x y mixedPart :=
  Tensor.transfer (a:=Vector.rent left SlotB.costs grants) (b:=Vector.rent right SlotB.costs grants)
    (c:=fee) integrity.2 checkedMain checkedAux nn ny valid
    (Vector.total (Nat.cast_nonneg _) cost graph integrity.1 affine)

end IntervalB

namespace IntervalC

theorem integrity : Vector.positive 78 grants ∧ Tensor.inRange 78 uses := by decide +kernel

theorem certificate {x y z : ℕ → ℝ}
    (nn : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (valid : ∀ i, 0 ≤ Tensor.value 12 x (prices i))
    (cost : ∀ i < 78, 0 ≤ Vector.amount z i SlotC.costs)
    (graph : ∀ i ∈ Vector.labels SlotC.costs,
      Tensor.value 12 x (left i) + Tensor.value 17 y (right i) = (denom:ℝ)*z i)
    (affine : ∀ i ∈ Vector.labels grants,
      0 ≤ Tensor.value 12 x (left i) + Tensor.value 17 y (right i)) :
    0 ≤ Tensor.polynomial 12 x purePart + Tensor.Mixed.polynomial 12 17 x y mixedPart :=
  Tensor.transfer (a:=Vector.rent left SlotC.costs grants) (b:=Vector.rent right SlotC.costs grants)
    (c:=fee) integrity.2 checkedMain checkedAux nn ny valid
    (Vector.total (Nat.cast_nonneg _) cost graph integrity.1 affine)

end IntervalC

end
end HP3D.Profile.Compact
