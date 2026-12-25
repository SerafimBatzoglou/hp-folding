module

public import FccHP.MixPath

/-! Mean and centered mean of the traversal count conditional on the start. -/
@[expose] public section
namespace FccHP.Mix
open Expander
variable {X I : Type} (P : Equiv.Perm (X × I)) (B : X × I → ℚ)
variable [Fintype I] [Nonempty I]
variable [Fintype X] [Nonempty X]

def centered (n : ℕ) (x : X) := first P B n x - n*avg B

theorem first_mean (n : ℕ) : avg (first P B n) = n*avg B := by
  induction n with
  | zero =>
    have e : first P B 0 = fun _ => 0 := by funext x; simp [first,hits,avg_const]
    simp [e,avg_const]
  | succ n ih =>
    rw [first_step,avg_add,walk_mean,ih,show avg (means B) = avg B from (avg_prod B).symm]
    push_cast
    ring

theorem centered_zero (n : ℕ) : avg (centered P B n) = 0 := by
  unfold centered
  rw [avg_sub,first_mean,avg_const,sub_self]

omit [Nonempty X] in
theorem centered_step (n : ℕ) :
    centered P B (n+1) = fun x => (means B x - avg B) + walk P (centered P B n) x := by
  funext x
  unfold centered
  rw [first_step,walk_sub]
  have t : walk P (fun _ => (n:ℚ)*avg B) x = (n:ℚ)*avg B := avg_const _
  dsimp only
  rw [t]
  push_cast
  ring

omit [Nonempty I] in
theorem centered_bound : energy (fun x => means B x - avg B) ≤ energy B := by
  have t := variance (means B)
  rw [show avg (means B) = avg B from (avg_prod B).symm] at t
  linarith only [t,sq_nonneg (avg B),means_le B]

omit [Nonempty X] in
theorem second_mean (n : ℕ) : avg (second P B (n+1)) =
    energy B + 2*avg (fun e => B e * first P B n (P e).1) + avg (second P B n) := by
  rw [second_step,avg_add,avg_add,avg_scale,walk_mean]
  unfold means energy
  rw [avg_prod (fun e => B e ^ 2),avg_prod (fun e => B e * first P B n (P e).1)]

end FccHP.Mix
