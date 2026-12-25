module

public import HP3D.CompactSidesARest
public import HP3D.CompactSidesAValue

/-! The full score comparison on the gap interval 187/1000 to 190/1000. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace SidesA
open HP3D.Wide Middle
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
    exact ShortA.proved h i hi
  exact Vector.transfer (a:=Vector.rent left front grants) (b:=Vector.rent right front grants)
    (c:=fee) (s:=denom) integrity.2 checkedMain checkedAux checkedRest nn ny
    (fun i => (h.unit i).1) valid (Vector.joint (Nat.cast_nonneg _) good graph integrity.1 affine)

theorem solved {p : ArcId → ℝ} (h : Flow p) (d : DomainLeft (observe (col p)))
    (q : Clear.Interior (observe (col p)))
    (v : col p 4 ≤ 1/20) (g : 187/1000 ≤ col p 2) (u : col p 2 ≤ 190/1000) :
    (observe (col p)).target ≤ score (col p) := by
  have t := input h q.short g u q.long v
  have a := certificate t.nn t.ny h (valid t) (graph t) (affine t)
  rw [actual t] at a
  apply sub_nonneg.mp
  exact (nonneg_of_mul_nonneg_right a (by norm_num [scale])).trans
    (Six.certified Six.readyB Six.estimatesB h d q g
      (by change col p 2 ≤ 205/1000; linarith only [u]) v false)

end SidesA

end
end HP3D.Profile.Compact
