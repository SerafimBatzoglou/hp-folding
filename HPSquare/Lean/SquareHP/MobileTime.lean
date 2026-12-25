module

public import SquareHP.Flight
public import SquareHP.Spacing
public import SquareHP.Bearing
import Mathlib.Tactic.Linarith

/-! A condition on lengths internal to a mobile piece. No condition is
    imposed at all on the two movements between distinct pieces. -/
@[expose] public section
namespace SquareHP.Rails.Size

theorem K_lower (s : Size) : 1000000 ≤ s.K := by
  have a := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1)
    (show 1 ≤ (s.m:ℤ)+1 by omega) 20
  rw [one_pow] at a
  unfold K
  omega

namespace Plan
variable (P : Plan)

def internal (j : ℕ) :=
  P.movement 10 (j+1) false + P.movement 10 (j+1) true =
    P.z 10 j + P.z 10 (j+1) + 4*P.size.wNat

def drift : ℤ := 221*(P.Z:ℤ) / P.size.K
def reading (j : ℕ) : ℤ := 2*(P.z 10 j:ℤ)/5

theorem mobile_time {j : ℕ} (M : P.internal j) :
    P.flight 10 j = P.z 10 j + P.z 10 (j+1) + 5*P.size.wNat + 118*93 := by
  unfold internal at M
  rw [flight,show P.size.pitch 10 = 3 by rfl]
  omega

theorem drift_limit : 0 ≤ P.drift ∧ P.size.K*P.drift ≤ 221*P.Z ∧ 1000*P.drift < P.Z := by
  have u := P.size.K_lower
  have w : 0 < (P.Z:ℤ) := by unfold Z; omega
  have b : 0 ≤ P.drift := Int.ediv_nonneg (by omega) (by omega)
  have a : P.size.K*P.drift ≤ 221*P.Z := by
    rw [mul_comm]
    exact Int.ediv_mul_le _ (by omega : P.size.K ≠ 0)
  have g := mul_le_mul_of_nonneg_right u b
  exact ⟨b,a,by omega⟩

namespace Scaled
variable {P} (H : P.Scaled) {j : ℕ}
include H

theorem reading_bounds (hj : j < P.size.groups) :
    P.drift < P.reading j ∧ P.size.ordinaryMass < P.reading j ∧
    100*P.cut 10 j < P.reading j ∧ P.reading j < (P.z 10 j:ℤ) := by
  have h : Program.Block 10 := .inr (.inl rfl)
  have := H.active_bounds h (j := j) hj
  have := H.radius h (j := j) hj
  have := P.drift_limit
  unfold reading
  omega

theorem flight_margin {j : ℕ} (M : P.internal j) :
    P.size.K*((P.flight 10 j:ℤ) - P.z 10 j - P.z 10 (j+1)) < P.Z := by
  have a := (H.precision (le_refl P.Z)).coarse
  have w := P.size.weight_margin
  have := P.size.mass_pos
  have := P.size.large_K
  have e : (P.flight 10 j:ℤ) - P.z 10 j - P.z 10 (j+1) < 100*(P.size.wNat:ℤ) := by
    rw [P.mobile_time M]
    omega
  have v := mul_lt_mul_of_pos_left e (show 0 < P.size.K by omega)
  linarith only [a,v]

end Scaled

end Plan
end SquareHP.Rails.Size
