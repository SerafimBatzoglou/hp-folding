module
public import TriAPX.Nominal

/-! The sixth power spacing in Section 8 absorbs all timing errors
at once. The absolute bound below is in lattice steps. -/
@[expose] public section
namespace TriAPX

def overhead (q T j b e : ℤ) := (30+q)*T+(2*j+800)*b+100*e

structure RowScale (E R M m T q j b e : ℤ) extends FloorScale E R M m T q where
  multiple : M = 10^24*(q+1)^6*m
  spacing_local : 0 ≤ e ∧ e ≤ T
  cells : 0 ≤ j ∧ j ≤ 10^5*(q+1)
  lift : 0 ≤ b ∧ b ≤ 6*(q+1)*m

namespace RowScale
variable {E R M m T q j b e : ℤ} (h : RowScale E R M m T q j b e) (minimum : 10 ≤ E)
include h minimum

theorem huge : 10^6*m ≤ M := by
  have := h.rows
  have := h.toFloorScale.fine minimum
  have p : 1 ≤ (q+1)^6 := one_le_pow₀ (by omega)
  rw [h.multiple]
  exact mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem budget :
    100000*(overhead q T j b e + 49*e + 20*E) ≤ M := by
  have := h.rows
  have := h.spacing
  have := h.spacing_local
  have := h.toFloorScale.fine minimum
  have t : 0 < m := by omega
  have b0 : 0 ≤ 2*j+800 := by have := h.cells; omega
  have b1 : 2*j+800 ≤ 201000*(q+1) := by have := h.cells; omega
  have u := mul_le_mul b1 h.lift.2 h.lift.1 (by omega)
  rw [show 201000*(q+1)*(6*(q+1)*m) = 1206000*((q+1)^2*m) by ring] at u
  have w := h.radius
  rw [mul_assoc] at w
  have r : (30+q)*T = (q+1)*T+29*T := by ring
  have p := pow_le_pow_right₀ (show 1 ≤ q+1 by omega) (show 2 ≤ (6:ℕ) by decide)
  have a := mul_le_mul_of_nonneg_right p t.le
  have c := mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1 ≤ q+1 by omega) (n := 2)) t.le
  rw [one_mul] at c
  rw [overhead,h.multiple,mul_assoc (10^24 : ℤ)]
  omega

end RowScale
end TriAPX
