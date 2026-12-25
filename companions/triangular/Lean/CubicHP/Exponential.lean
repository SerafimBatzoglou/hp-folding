module

public import CubicHP.CodedRecovery

/-! Elementary estimates for the loss, bit width and travel factors.
    No real asymptotics or floating point arithmetic is needed. -/
@[expose] public section
namespace CubicHP.Code
variable {r : ℕ}

theorem ten_scale (r : ℕ) : r ≤ 2^(4+r/10) := by
  have h : r/10 < 2^(r/10) := Nat.lt_two_pow_self
  rw [Nat.pow_add]
  omega

theorem power_bound {a b : ℕ} (h : a + (4+r/10)*b ≤ r) : 2^a*r^b ≤ 2^r := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ten_scale r) b)).trans ?_
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) h

theorem geometry_factor (big : 4096 ≤ r) : 4000*K (r^4) ≤ 2^r := by
  have := Nat.one_le_pow 4 r (by omega)
  refine le_trans ?_ (power_bound (a := 16) (b := 4) (by omega))
  unfold K
  omega

theorem expansion_factor (big : 4096 ≤ r) : 20*r^9 ≤ 2^r := by
  refine le_trans ?_ (power_bound (a := 5) (b := 9) (by omega))
  omega

theorem symbol_bits (big : 4096 ≤ r) : 2*r*(20*r+1) ≤ r^4 := by
  have one : 2*r*(20*r+1) ≤ 2*r*(21*r) := Nat.mul_le_mul_left _ (by omega)
  have two : 42 ≤ r^2 := le_trans (by omega : 42 ≤ r) (Nat.le_pow (by decide))
  refine one.trans ?_
  rw [show 2*r*(21*r) = 42*r^2 by rw [Nat.pow_two,show 42=2*21 by rfl]; ac_rfl,
    show r^4 = r^2*r^2 from Nat.pow_add r 2 2]
  exact Nat.mul_le_mul_right _ two

theorem list_volume (big : 4096 ≤ r) :
    2*(2*(2*2^(5*r))+1)^3 ≤ 2^(20*r) := by
  have := Nat.one_le_pow (5*r) 2 (by decide)
  have h : 2*(2*2^(5*r))+1 ≤ 2^(3+5*r) := by rw [Nat.pow_add]; omega
  refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 3)).trans ?_
  rw [← Nat.pow_mul,← Nat.pow_one 2,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end CubicHP.Code
