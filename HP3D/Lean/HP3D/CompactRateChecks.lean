module

public import HP3D.CompactRatesDRest

/-! The support and sign tests for the four match intervals using both scan orders. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

open HP3D.Wide

namespace RatesA

theorem certificate {x y : ℕ → ℝ} {p : ArcId → ℝ}
    (nn : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i) (h : Flow p)
    (valid : ∀ i, 0 ≤ Tensor.value 18 x (prices i))
    (graph : ∀ i ∈ Vector.labels front,
      Tensor.value 18 x (left i) + Tensor.value 7 y (right i) = (denom:ℝ)*col p i)
    (affine : ∀ i ∈ Vector.labels grants,
      0 ≤ Tensor.value 18 x (left i) + Tensor.value 7 y (right i)) :
    0 ≤ Tensor.polynomial 18 x purePart + Vector.part 18 x (col p) rule back := by
  have good : ∀ i < 171, 0 ≤ Vector.amount (col p) i (front++back) := by
    intro i hi
    rw [front,back,Vector.separate]
    exact FourA.proved h i hi
  exact Vector.transfer (a:=Vector.rent left front grants) (b:=Vector.rent right front grants)
    (c:=fee) (s:=denom) integrity.2 checkedMain checkedAux checkedRest nn ny
    (fun i => (h.unit i).1) valid (Vector.joint (Nat.cast_nonneg _) good graph integrity.1 affine)

end RatesA

namespace RatesB

theorem certificate {x y : ℕ → ℝ} {p : ArcId → ℝ}
    (nn : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i) (h : Flow p)
    (valid : ∀ i, 0 ≤ Tensor.value 20 x (prices i))
    (graph : ∀ i ∈ Vector.labels front,
      Tensor.value 20 x (left i) + Tensor.value 7 y (right i) = (denom:ℝ)*col p i)
    (affine : ∀ i ∈ Vector.labels grants,
      0 ≤ Tensor.value 20 x (left i) + Tensor.value 7 y (right i)) :
    0 ≤ Tensor.polynomial 20 x purePart + Vector.part 20 x (col p) rule back := by
  have good : ∀ i < 210, 0 ≤ Vector.amount (col p) i (front++back) := by
    intro i hi
    rw [front,back,Vector.separate]
    exact FourB.proved h i hi
  exact Vector.transfer (a:=Vector.rent left front grants) (b:=Vector.rent right front grants)
    (c:=fee) (s:=denom) integrity.2 checkedMain checkedAux checkedRest nn ny
    (fun i => (h.unit i).1) valid (Vector.joint (Nat.cast_nonneg _) good graph integrity.1 affine)

end RatesB

namespace RatesC

theorem certificate {x y : ℕ → ℝ} {p : ArcId → ℝ}
    (nn : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i) (h : Flow p)
    (valid : ∀ i, 0 ≤ Tensor.value 20 x (prices i))
    (graph : ∀ i ∈ Vector.labels front,
      Tensor.value 20 x (left i) + Tensor.value 7 y (right i) = (denom:ℝ)*col p i)
    (affine : ∀ i ∈ Vector.labels grants,
      0 ≤ Tensor.value 20 x (left i) + Tensor.value 7 y (right i)) :
    0 ≤ Tensor.polynomial 20 x purePart + Vector.part 20 x (col p) rule back := by
  have good : ∀ i < 210, 0 ≤ Vector.amount (col p) i (front++back) := by
    intro i hi
    rw [front,back,Vector.separate]
    exact FourC.proved h i hi
  exact Vector.transfer (a:=Vector.rent left front grants) (b:=Vector.rent right front grants)
    (c:=fee) (s:=denom) integrity.2 checkedMain checkedAux checkedRest nn ny
    (fun i => (h.unit i).1) valid (Vector.joint (Nat.cast_nonneg _) good graph integrity.1 affine)

end RatesC

namespace RatesD

theorem certificate {x y : ℕ → ℝ} {p : ArcId → ℝ}
    (nn : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i) (h : Flow p)
    (valid : ∀ i, 0 ≤ Tensor.value 20 x (prices i))
    (graph : ∀ i ∈ Vector.labels front,
      Tensor.value 20 x (left i) + Tensor.value 7 y (right i) = (denom:ℝ)*col p i)
    (affine : ∀ i ∈ Vector.labels grants,
      0 ≤ Tensor.value 20 x (left i) + Tensor.value 7 y (right i)) :
    0 ≤ Tensor.polynomial 20 x purePart + Vector.part 20 x (col p) rule back := by
  have good : ∀ i < 210, 0 ≤ Vector.amount (col p) i (front++back) := by
    intro i hi
    rw [front,back,Vector.separate]
    exact FourD.proved h i hi
  exact Vector.transfer (a:=Vector.rent left front grants) (b:=Vector.rent right front grants)
    (c:=fee) (s:=denom) integrity.2 checkedMain checkedAux checkedRest nn ny
    (fun i => (h.unit i).1) valid (Vector.joint (Nat.cast_nonneg _) good graph integrity.1 affine)

end RatesD

end
end HP3D.Profile.Compact
