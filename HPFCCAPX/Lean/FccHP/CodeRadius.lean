module

public import FccHP.CodePowers

/-! Check the constants against the actual width alphabet and
Cartesian box volume. -/
@[expose] public section
namespace FccHP.Coding
open Alphabet
variable {r s t h i : ℕ}

theorem Large.radius_bound (big : Large r) : 4*radius (r^4) ≤ 2^r := by
  have unit : 1 ≤ r^4 := Nat.pow_pos (by have := big.lower; omega)
  have capBound : cap (r^4) ≤ 14752*r^4 := by unfold cap base period; omega
  have coeff : 4*(10^8*216*14752) ≤ r^8 :=
    (show 4*(10^8*216*14752) ≤ 4096^8 by decide).trans (Nat.pow_le_pow_left big.lower 8)
  calc
    _ ≤ 4*(10^8*(216*r^4)*(14752*r^4)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ capBound)
    _ = 4*(10^8*216*14752)*(r^4*r^4) := by ac_rfl
    _ ≤ r^8*(r^4*r^4) := Nat.mul_le_mul_right _ coeff
    _ = r^16 := by rw [← Nat.pow_add,← Nat.pow_add]
    _ ≤ _ := big.poly

theorem Large.volume (big : Large r) : 2*(4*(2^(5*r))+1)^3 ≤ 2^(20*r) := by
  have lo := big.lower
  have pos : 0 < 2^(5*r) := Nat.pow_pos (by decide)
  calc
    _ ≤ 2*(2^3*2^(5*r))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^(1+(3+5*r)*3) := by rw [← Nat.pow_add,← Nat.pow_mul,Nat.pow_add 2 1,pow_one]
    _ ≤ _ := two_mono (by omega)

theorem Large.parent_scale (big : Large r) {F R L : ℕ}
    (f : 4*F ≤ 2^r) (child : 4*R ≤ 2^(4*r)) (block : L ≤ 2^(3*r)) :
    4*R+2*(F*L) ≤ 2^(5*r) := by
  have extra := Nat.mul_le_mul (show 2*F ≤ 2^r by omega) block
  rw [Nat.mul_assoc 2,← Nat.pow_add,show r+3*r = 4*r by omega] at extra
  have two := two_mono (show 4*r+1 ≤ 5*r by have := big.lower; omega)
  rw [Nat.pow_succ] at two
  omega

end FccHP.Coding
