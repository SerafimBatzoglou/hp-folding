module

public import CubicHP.Scales

/-! The separation radius at one level includes both trips to
    parent references and the entire child comparison distance. -/
@[expose] public section
namespace CubicHP.Code
variable {r : ℕ}

theorem radius_bound (h : 4096 ≤ r) (i : ℕ) : 4*radius r i ≤ 2^(4*scale r i) := by
  have big := h.trans (scale_le r i)
  cases i with
  | zero =>
    rw [radius,scale]
    have k := geometry_factor h
    have e : 2*2^r ≤ 2^(4*r) := by
      rw [Nat.mul_comm,← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | succ j =>
    rw [radius,show 4 = 2^2 by rfl,← Nat.pow_add]
    have := scale_jump h j
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem travel_factor (h : 4096 ≤ r) (i : ℕ) :
    4000*K (r^4)*span r (i+1) ≤ 2^(4*scale r i) := by
  refine (Nat.mul_le_mul (geometry_factor h) (span_bound h i)).trans ?_
  rw [← Nat.pow_add]
  have := scale_le r i
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem scale_gap (h : 4096 ≤ r) (i : ℕ) :
    4*radius r i + 2000*K (r^4)*(ports r i*span r i) +
    2000*K (r^4)*(ports r i*span r i) ≤ radius r (i+1) := by
  have big := h.trans (scale_le r i)
  have budget := travel_factor h i
  rw [span,Nat.mul_assoc 4000] at budget
  have child := radius_bound h i
  have total : 2*2^(4*scale r i) ≤ radius r (i+1) := by
    rw [radius,Nat.mul_comm,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mul_assoc 2000]
  omega

end CubicHP.Code
