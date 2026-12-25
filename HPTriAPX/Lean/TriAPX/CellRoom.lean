module
public import TriAPX.ChooseRows

/-! Quantitative space for the thin path and for the extra steps in
each row. All divisions below are over integers. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open Slots
variable (P : Dimensions)

def port := 25*spanBudget 1 P.D.spacing
def layer := P.T/2

theorem terminal : 0 < P.port ∧ 4000*P.port = P.D.error := by
  unfold port DiskLabels.error DiskLabels.K spanBudget DiskLabels.spacing
  push_cast
  omega

theorem scaleSeparation : 10^24*(((P.q : ℤ)+1)*P.m) ≤ P.M := by
  have h : 1 ≤ (P.q : ℤ)+1 := by omega
  have u := pow_le_pow_right₀ h (by decide : 1 ≤ (6 : ℕ))
  rw [pow_one] at u
  rw [P.conversion,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (by decide))
    (by have := P.sizes; have := P.localMin; omega)

theorem layerFit : 4 ≤ P.layer ∧ P.layer ≤ P.m ∧ P.layer%2 = 0 ∧
    2*P.layer = P.T := by
  obtain ⟨a,eq⟩ := P.divisible.1
  have := P.floorScale.fine (by have := P.frame; omega)
  unfold layer
  omega

theorem stackWidth : Thin.width P.m P.layer < 8000000*((P.q : ℤ)+1)*P.m+3 := by
  have h := P.layerFit
  have hp : 0 < P.layer := by omega
  have t := (Thin.capacity P.m hp).2.2
  have eq : P.m = 10^6*((P.q : ℤ)+1)*(2*P.layer) := by rw [h.2.2.2]; rfl
  apply lt_of_mul_lt_mul_left _ hp.le
  calc
    _ < 4*P.m^2+3*P.layer := t
    _ = P.layer*(8000000*((P.q : ℤ)+1)*P.m+3) := by rw [eq]; ring

theorem releaseRoom : 20*(P.port+1+Thin.width P.m P.layer) < P.step := by
  have w := P.stackWidth
  rw [mul_assoc 8000000] at w
  have := P.scaleSeparation
  have := P.terminal
  have := P.sizes
  have := P.grid
  have := le_mul_of_one_le_left (show 0 ≤ P.m by omega)
    (show 1 ≤ (P.q : ℤ)+1 by omega)
  omega

theorem detourRoom {i : ℕ} (h : i ≤ P.q+1) :
    2 ∣ P.lift i ∧ 2*P.lift i+10 < P.step/5-P.step/8 := by
  have a := (P.liftBound h).2
  rw [mul_assoc 6] at a
  have := P.scaleSeparation
  have := P.grid
  have := P.sizes
  have := P.localMin
  have := le_mul_of_one_le_left (show 0 ≤ P.m by omega)
    (show 1 ≤ (P.q : ℤ)+1 by omega)
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _,by omega⟩

theorem phaseRoom {i : ℕ} (h : i ≤ P.q+1) {p : ℤ} (lo : 0 ≤ p) (hi : p ≤ 4) :
    2 ∣ approachExtra P.M (P.lift i) p ∧ 0 ≤ approachExtra P.M (P.lift i) p ∧
    approachExtra P.M (P.lift i) p < 5*P.M := by
  have b := P.liftBound h
  rw [mul_assoc 6] at b
  have := P.scaleSeparation
  have := P.buffer
  have pos : 0 < P.M := by omega
  have u := mul_le_mul_of_nonneg_right hi pos.le
  have v := mul_le_mul_of_nonneg_right hi b.1
  have r := mul_nonneg lo pos.le
  have s := mul_nonneg lo b.1
  have d : 2 ∣ P.M := by rw [P.grid.1]; exact dvd_mul_of_dvd_left (by decide) _
  rw [approachExtra,mul_assoc 200]
  exact ⟨dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_left (by decide) _),
    by omega,by omega⟩

end TriAPX.Patch.Dimensions
