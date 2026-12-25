module

public import FccHP.MixMoment

/-! Convert a first moment supported on rejected samples and the verified second moment to a rate. -/
@[expose] public section
namespace FccHP.Mix
open Expander
variable {W : Type} [Fintype W]

def flag (r : W → Bool) (w : W) : ℚ := if r w then 1 else 0

theorem supported (r : W → Bool) (y : W → ℚ) (h : ∀ w, r w = false → y w = 0) :
    (avg y)^2 ≤ avg (flag r)*energy y := by
  have a : (fun w => flag r w * y w) = y := by
    funext w
    cases e : r w with
    | false => simp [flag,e,h w e]
    | true => simp [flag,e]
  have b : (fun w => (flag r w)^2) = flag r := by
    funext w
    unfold flag
    split <;> norm_num
  change (avg (fun w => y w))^2 ≤ _
  have t : (avg (fun w => flag r w * y w))^2 ≤
      avg (fun w => (flag r w)^2)*energy y :=
    Finset.expect_mul_sq_le_sq_mul_sq _ _ _
  rwa [a,b] at t

theorem rate_min {z p c : ℚ} (nz : 0 ≤ z) (np : 0 ≤ p) (nc : 0 ≤ c)
    (ineq : z^2 ≤ p*(c*z+4*z^2)) : min 1 z ≤ p*(c+4) := by
  rcases nz.eq_or_lt with e|pos
  · rw [← e,min_eq_right (by norm_num : (0:ℚ) ≤ 1)]
    positivity
  have q : z ≤ p*(c+4*z) := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [ineq]
  have m : min 1 z * (c+4*z) ≤ (c+4)*z := by
    linarith only [mul_le_mul_of_nonneg_right (min_le_right (1:ℚ) z) nc,
      mul_le_mul_of_nonneg_right (min_le_left (1:ℚ) z) nz]
  apply le_of_mul_le_mul_right _ pos
  linarith only [mul_le_mul_of_nonneg_left q (le_min zero_le_one nz),
    mul_le_mul_of_nonneg_left m np]

theorem reject (r : W → Bool) (y : W → ℚ) {z a c : ℚ} (nz : 0 ≤ z) (nc : 0 ≤ c)
    (h : ∀ w, r w = false → y w = 0) (u : z ≤ a * avg y) (v : energy y ≤ c*z+4*z^2) :
    min 1 z ≤ a^2 * avg (flag r) * (c+4) := by
  have n : 0 ≤ avg (flag r) := Finset.expect_nonneg fun i _ => by unfold flag; split <;> norm_num
  apply rate_min nz (by positivity) nc
  have t := (sq_le_sq₀ nz (nz.trans u)).mpr u
  rw [mul_pow] at t
  exact t.trans ((mul_le_mul_of_nonneg_left
    ((supported r y h).trans (mul_le_mul_of_nonneg_left v n)) (sq_nonneg a)).trans_eq
      (mul_assoc _ _ _).symm)

end FccHP.Mix
