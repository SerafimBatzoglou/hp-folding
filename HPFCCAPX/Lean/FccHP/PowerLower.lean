module

public import FccHP.PowerFactor

/-! Plurality at both ends bounds the first moment after averaging over lengths. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b t : ℕ}

variable (P : Equiv.Perm (X × I)) (R : X → Report I A t)

variable [DecidableEq A] [Fintype A] [Fintype I] [Nonempty I] (m : Menu A) (u : X × I → Bool)

theorem both (e : X × I) :
    (t:ℚ)^2 * mark u e ≤ (Fintype.card A:ℚ)^2 *
      (mark u e * popularity P R (decode P R m) e.1 * popularity P R (decode P R m) (P e).1) := by
  have p := popular P R m e.1
  have q := popular P R m (P e).1
  have r := mul_le_mul p q (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans p)
  linarith only [mul_le_mul_of_nonneg_right r (mark_pos u e)]

variable [Fintype X]

theorem first_sum (rev : Function.Involutive P) :
    (t:ℚ)^2 * avg (mark u) ≤ (Fintype.card A:ℚ)^2 *
    (Fintype.card (Length t) * avg (score P R (decode P R m) u)) := by
  rw [identity P R _ _ rev,← avg_scale,← avg_scale]
  exact avg_le (both P R m u)

theorem first_bound (rev : Function.Involutive P) (pos : 0 < t) :
    (t:ℚ) * avg (mark u) ≤ 2*(Fintype.card A:ℚ)^2 * avg (score P R (decode P R m) u) := by
  have a : (Fintype.card (Length t):ℚ) ≤ 2*t := by
    rw [Fintype.card_fin]
    exact_mod_cast Nat.sub_le (2*t) 1
  have b : 0 ≤ avg (score P R (decode P R m) u) :=
    Finset.expect_nonneg fun z _ => score_nonneg P R _ u z
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < t by exact_mod_cast pos)
  linarith only [first_sum P R m u rev,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right a b) (sq_nonneg (Fintype.card A:ℚ))]

end FccHP.Power
