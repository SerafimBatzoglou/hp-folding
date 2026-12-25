module

public import FccHP.MixCentered

/-! Two square inequalities suffice for a bound independent of the walk length. -/
@[expose] public section
namespace FccHP.Mix
open Expander
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

theorem weighted (f g : X → ℚ) (k : ℚ) :
    (k-1)*energy (fun x => f x + g x) ≤ k*(k-1)*energy f + k*energy g := by
  unfold energy
  rw [← avg_scale,← avg_scale,← avg_scale,← avg_add]
  apply avg_le
  intro x
  linarith only [sq_nonneg ((k-1)*f x-g x)]

theorem cross (f g : X → ℚ) (k : ℚ) :
    2*k*avg (fun x => f x*g x) ≤ k^2*energy f + energy g := by
  unfold energy
  rw [← avg_scale,← avg_scale,← avg_add]
  apply avg_le
  intro x
  linarith only [sq_nonneg (k*f x-g x)]

theorem stable {k b u : ℚ} (pos : 1 < k) (h : b*k^2 ≤ (k-1)^2)
    (f g : X → ℚ) (m : energy f ≤ u) (n : energy g ≤ b*(k^2*u)) :
    energy (fun x => f x + g x) ≤ k^2*u := by
  have pu := (nonneg _).trans m
  have p : 0 < k-1 := by linarith
  have a : energy g ≤ (k-1)^2*u := by
    rw [← mul_assoc] at n
    exact n.trans (mul_le_mul_of_nonneg_right h pu)
  apply le_of_mul_le_mul_left _ p
  linarith only [weighted f g k,mul_le_mul_of_nonneg_left m (show 0 ≤ k*(k-1) by positivity),
    mul_le_mul_of_nonneg_left a (show 0 ≤ k by linarith)]

end FccHP.Mix
