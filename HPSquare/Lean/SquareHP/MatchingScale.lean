module

public import SquareHP.InventoryDecode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Use the scale specified in PASSES. Express every margin as an
    integer product and prove the exact common denominator identities. -/
@[expose] public section
namespace SquareHP.Rails.Size
variable (s : Size)

def unitZ : ℤ := 100*s.K^2*s.wNat
def etaZ : ℤ := 10^67*((s.m:ℤ)+1)^34*s.wNat
def lambdaZ : ℤ := 10*s.etaZ
def tauZ : ℤ := 100*s.lambdaZ

theorem factor_Z : s.unitZ = 10^15*((s.m:ℤ)+1)^6*s.etaZ := by
  unfold unitZ K etaZ
  ring

theorem tau_exact : 10^12*((s.m:ℤ)+1)^6*s.tauZ = s.unitZ := by
  rw [s.factor_Z]
  unfold tauZ lambdaZ
  ring

theorem eta_pos : 0 < s.etaZ := by
  have h : 0 < (s.wNat:ℤ) := by have := s.weight_margin; omega
  unfold etaZ
  exact mul_pos (mul_pos (by decide) (pow_pos (by omega) _)) h

theorem eta_even : s.etaZ % 4 = 0 := by
  unfold etaZ
  rw [show (10:ℤ)^67*((s.m:ℤ)+1)^34*s.wNat =
      10^67*(((s.m:ℤ)+1)^34*s.wNat) by rw [mul_assoc]]
  omega

theorem factor_lower : 10^15*((s.m:ℤ)+1)*s.etaZ ≤ s.unitZ := by
  have u : 1 ≤ (s.m:ℤ)+1 := by omega
  have t := pow_le_pow_right₀ u (show 1 ≤ (6:ℕ) by decide)
  rw [pow_one] at t
  rw [s.factor_Z]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t (by decide)) s.eta_pos.le

theorem unit_lower : 10^15*s.etaZ ≤ s.unitZ := by
  have k := mul_le_mul_of_nonneg_right (show 1 ≤ (s.m:ℤ)+1 by omega) s.eta_pos.le
  linarith only [k,s.factor_lower]

theorem unit_even : s.unitZ % 4 = 0 := by
  unfold unitZ
  rw [mul_assoc]
  omega

theorem fine_error {e : ℤ} (b : 10^19*((s.m:ℤ)+1)^6*e ≤ s.unitZ) :
    10000*e ≤ s.etaZ := by
  rw [s.factor_Z] at b
  apply le_of_mul_le_mul_left _ (show 0 < 10^15*((s.m:ℤ)+1)^6 from
    mul_pos (by decide) (pow_pos (by omega) _))
  linarith only [b]

theorem units {e : ℤ} (pos : 0 ≤ e) (b : 10000*e ≤ s.etaZ) :
    Strip.Units s.unitZ s.lambdaZ s.etaZ e := by
  have := s.unit_lower
  have := s.eta_pos
  unfold lambdaZ
  exact ⟨by omega,s.unit_even,pos,by omega,by omega,by omega,by omega⟩

theorem trim_bound {e : ℤ} (b : 10000*e ≤ s.etaZ) :
    2*e+2*s.etaZ*s.m ≤ s.unitZ := by
  have h := mul_nonneg s.eta_pos.le (show (0:ℤ) ≤ s.m by omega)
  linarith only [b,h,s.factor_lower,s.eta_pos]

end SquareHP.Rails.Size
