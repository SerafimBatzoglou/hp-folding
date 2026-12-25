module

public import FccHP.MixFluctuation

/-! The stationary second moment of the number of marked traversals is bounded uniformly in the marking. -/
@[expose] public section
namespace FccHP.Mix
open Expander
variable {X I : Type} (P : Equiv.Perm (X × I)) (B : X × I → ℚ)
variable [Fintype I] [Nonempty I]
variable [Fintype X] [Nonempty X]

variable {b k : ℚ} (rate : Contracts P b) (lo : 0 ≤ b) (pos : 1 < k) (bound : b*k^2 ≤ (k-1)^2)
include rate lo pos bound

theorem moment (n : ℕ) :
    avg (second P B n) ≤ (1+2*k)*n*energy B + ((n:ℚ)*avg B)^2 := by
  induction n with
  | zero =>
    have t : second P B 0 = fun _ => 0 := by
      funext x
      simp [second,energy,hits,avg_const]
    simp [t,avg_const]
  | succ n ih =>
    rw [second_mean]
    push_cast
    linarith only [ih,mixed_mean P B rate lo pos bound n,sq_nonneg (avg B)]

def mark (u : X × I → Bool) (e : X × I) : ℚ := if u e then 1 else 0

omit rate lo pos bound [Nonempty I] [Nonempty X] in
theorem mark_energy (u : X × I → Bool) : energy (mark u) = avg (mark u) := by
  apply congrArg avg
  funext e
  unfold mark
  split <;> norm_num

theorem count_moment (u : X × I → Bool) (n : ℕ) :
    energy (fun w : X × Path I n => hits P (mark u) n w.1 w.2) ≤
      (1+2*k)*n*avg (mark u) + ((n:ℚ)*avg (mark u))^2 := by
  have h := moment P (mark u) rate lo pos bound n
  rw [mark_energy] at h
  rw [energy_rows]
  exact h

end FccHP.Mix
