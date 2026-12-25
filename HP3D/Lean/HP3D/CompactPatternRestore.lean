module

public import HP3D.CompactPatternBound
public import HP3D.CompactVertexA

/-! Restore the two original linear columns before shifting the larger-match coordinates. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
def restored (D L : Kernel) : Kernel :=
  fun i j => L i j + if j = 3 ∨ j = 4 then 10*D i 10 else 0

theorem last_column (p : ℕ → ℝ) (D : Kernel) (h : D 10 10 = 0) :
    triangle 11 p D = triangle 10 p D + ∑ i ∈ range 10, p i*(p 10*D i 10) := by
  unfold triangle
  rw [sum_range_succ]
  have u : (∑ j ∈ range 11, if 10 ≤ j then p 10*p j*D 10 j else 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    split
    · rw [show j = 10 by omega,h,mul_zero]
    rfl
  rw [u,add_zero,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [sum_range_succ,ite_eq_left (mem_range.mp hi).le,mul_assoc]

theorem restore_contract (z : ℕ → ℝ) (b : ℝ) (D L : Kernel) (i : ℕ) :
    contract 15 (dev z) (restored D L i) = contract 15 (dev z) (L i) +
      simplexPlus z b 10*D i 10 := by
  simp only [contract,restored,mul_add,sum_add_distrib]
  congr 1
  norm_num [Finset.sum_range_succ,dev,terms,Dual.amount,simplexPlus]
  ring

theorem restore_estimate (z : ℕ → ℝ) (b C : ℝ) (D L H : Kernel) (h : D 10 10 = 0) :
    estimate 11 (simplexPlus z b) (dev z) C D L H =
    estimate 10 (simplexPlus z b) (dev z) C D (restored D L) H := by
  unfold estimate linearPart
  simp only [last_column _ D h,restore_contract z b,mul_add,sum_add_distrib]
  ring

theorem first_band (z : ℕ → ℝ) :
    VertexA.expansion z =
      estimate 10 (simplexPlus z (187/1000)) (dev z)
        (Cube.baseValue 11 (simplexPlus z (187/1000)) VertexACube.scale VertexACube.base)
        (VertexA.D z) (restored (VertexA.D z) (VertexA.L z)) (VertexA.H z) := by
  apply restore_estimate
  simp [VertexA.D,realize,VertexAPair.charges,Dual.amount]

end Pattern
end
end HP3D.Profile.Compact
