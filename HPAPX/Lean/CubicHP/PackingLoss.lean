module

public import CubicHP.FoldLoss
import Mathlib.Tactic.Ring.Basic

/-! Cancel the packet count in the two loss estimates and absorb
    the coding collisions into a degree-dependent polynomial. -/
@[expose] public section
namespace CubicHP.Graph

theorem packed_bound {g j B d M k Δ t : ℕ} (pos : 0 < M)
    (cost : B*(d+g) ≤ 300000*(k*M)*(g+B*j))
    (readout : B*(M*t) ≤ B*(10^37*k^6*(d+g)) + 192*Δ*g*M) :
    B*t ≤ 10^43*k^7*(g+B*j) + 192*Δ*g := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [show M*(B*t) = B*(M*t) by ring]
  apply readout.trans
  rw [show B*(10^37*k^6*(d+g)) = 10^37*k^6*(B*(d+g)) by ring]
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left _ cost) _).trans ?_
  rw [show 10^37*k^6*(300000*(k*M)*(g+B*j)) =
        M*((10^37*300000)*(k^7*(g+B*j))) by ring,
      Nat.mul_add M, Nat.mul_comm (192*Δ*g) M, Nat.mul_assoc (10^43) (k^7)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))) _

def lossFactor (Δ r : ℕ) := (10^50+192*Δ)*r^28

theorem poly_bound {r : ℕ} (big : 4096 ≤ r) (g x Δ : ℕ) :
    10^43*K (r^4)^7*(g+x) + 192*Δ*g ≤ lossFactor Δ r*(g+x) := by
  have := Nat.one_le_pow 4 r (by omega)
  have k : K (r^4) ≤ 10*r^4 := by unfold K; omega
  have coef := Nat.mul_le_mul_left (10^43) (Nat.pow_le_pow_left k 7)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc] at coef
  unfold lossFactor
  rw [Nat.add_mul, Nat.add_mul]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ coef) ?_
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < r)))
    (Nat.le_add_right _ _)

end CubicHP.Graph
