module

public import FccHP.MixWeighted

/-! Uniform bound on the conditional fluctuation and its correlation with the initial edge. -/
@[expose] public section
namespace FccHP.Mix
open Expander
variable {X I : Type} (P : Equiv.Perm (X × I)) (B : X × I → ℚ)
variable [Fintype I] [Nonempty I]
variable [Fintype X] [Nonempty X]

variable {b k : ℚ} (rate : Contracts P b) (lo : 0 ≤ b) (pos : 1 < k) (bound : b*k^2 ≤ (k-1)^2)
include rate lo pos bound

theorem fluctuation (n : ℕ) :
    energy (centered P B n) ≤ k^2*energy B := by
  induction n with
  | zero =>
    have t : centered P B 0 = fun _ => 0 := by
      funext x
      simp [centered,first,hits,avg_const]
    rw [t,show energy (fun _ : X => (0:ℚ)) = 0 by simp [energy,avg_const]]
    exact mul_nonneg (sq_nonneg _) (nonneg _)
  | succ n ih =>
    rw [centered_step]
    exact stable pos bound _ _ (centered_bound B)
      ((rate _ (centered_zero P B n)).trans (mul_le_mul_of_nonneg_left ih lo))

theorem correlation (n : ℕ) :
    avg (fun e => B e * centered P B n (P e).1) ≤ k * energy B := by
  let g := fun e : X × I => centered P B n e.1
  have t : energy (fun e => g (P e)) ≤ k^2*energy B := by
    rw [perm_energy,lifted]
    exact fluctuation P B rate lo pos bound n
  have p := cross B (fun e => g (P e)) k
  change avg (fun e => B e * g (P e)) ≤ k * energy B
  apply le_of_mul_le_mul_left _ (show 0 < 2*k by linarith)
  linarith only [p,t]

theorem mixed_mean (n : ℕ) :
    avg (fun e => B e * first P B n (P e).1) ≤ k * energy B + n*(avg B)^2 := by
  have a := correlation P B rate lo pos bound n
  have t (e : X × I) : B e * centered P B n (P e).1 =
      B e * first P B n (P e).1 - ((n:ℚ) * avg B) * B e := by
    unfold centered
    ring
  simp only [t,avg_sub,avg_scale] at a
  linarith only [a]

end FccHP.Mix
