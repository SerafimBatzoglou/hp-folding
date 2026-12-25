module

public import HP3D.CompactPatternCoordinates

/-! Convert any sum over the ten masses against a linear form in the extended coordinates to the triangular convention. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
def half (F : Kernel) : Kernel := fun i j => if i < 10 then F i j else 0

def focus (D : Kernel) : Kernel := fun i j => if j < 10 ∧ i ≤ j then D i j else 0

variable {n k axis : ℕ} {lo : ℝ} {p q A : ℕ → ℝ}

theorem Coordinates.rows (c : Coordinates n k axis lo p q A) (F : Kernel) :
    triangle n q (foldPair (half F)) = ∑ i ∈ range 10, p i * contract n q (F i) := by
  rw [triangle_fold]
  have := c.size
  have sub : range 10 ⊆ range n := range_mono (by omega)
  unfold cross
  rw [← sum_subset sub (by
    intro i _ hi
    simp [half,show ¬i < 10 from fun h => hi (mem_range.mpr h)])]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  simp only [half,h,ite_true,c.first i h,contract]

theorem Coordinates.focus_eval (c : Coordinates n k axis lo p q A) (D : Kernel) :
    (∑ i ∈ range 10, p i*contract n q (focus D i)) = triangle 10 p D := by
  have := c.size
  have sub : range 10 ⊆ range n := range_mono (by omega)
  apply sum_congr rfl
  intro i _
  rw [contract,← sum_subset sub (by
    intro j _ hj
    simp [focus,show ¬j < 10 from fun h => hj (mem_range.mpr h)]),mul_sum]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  simp only [focus,h,true_and,c.first j h,mul_ite,mul_zero,mul_assoc]

end Pattern
end
end HP3D.Profile.Compact
