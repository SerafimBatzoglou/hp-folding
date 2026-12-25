module

public import HP3D.CompactNarrowBRest
public import HP3D.CompactNarrowBValue

/-! The full score comparison on the gap interval 173/1000 to 204/1000. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace NarrowB
open HP3D.Wide Narrow
open Middle (coords aux)
open Local.Batch.Quotient (observe)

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
    exact ExceptB.proved h i hi
  exact Vector.transfer (a:=Vector.rent left front grants) (b:=Vector.rent right front grants)
    (c:=fee) (s:=denom) integrity.2 checkedMain checkedAux checkedRest nn ny
    (fun i => (h.unit i).1) valid (Vector.joint (Nat.cast_nonneg _) good graph integrity.1 affine)

theorem solved {p : ArcId → ℝ} (h : Flow p) (d : DomainLeft (observe (col p)))
    (hit : (observe (col p)).target ≤ (observe (col p)).offer 32)
    (v : col p 4 ≤ 1/20) (g : 173/1000 ≤ col p 2) (u : col p 2 ≤ 204/1000) :
    (observe (col p)).target ≤ score (col p) := by
  have t := input h d hit g u v
  have a := certificate t.nn t.ny h (valid t) (graph t) (affine t)
  rw [actual t] at a
  apply sub_nonneg.mp
  exact (nonneg_of_mul_nonneg_right a (by norm_num [scale])).trans
    (Clear.band h (h.unit 1).1 v (by norm_num) g u (by norm_num) (by norm_num : (0:ℝ) ≤ 29/40))

end NarrowB

end
end HP3D.Profile.Compact
