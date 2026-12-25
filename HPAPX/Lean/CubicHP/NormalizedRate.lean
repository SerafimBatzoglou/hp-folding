module

public import CubicHP.OccurrenceCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Convert the port count to a failure fraction with the exact padding and mixing factors. -/
@[expose] public section
namespace CubicHP.Normalize

open Amplify Expansion
variable (P : Problem) {d n : ℕ} (h : P.rows ≤ n)
  (f : ∀ k, Port k d → Port k d) (inj : ∀ k, Function.Injective (f k)) (x : Fin n → Triple)

theorem forward_rate :
    (forward P h f inj).game.error x =
      ((faults P h f inj x).card : ℚ) / ((n:ℚ)*(3*d)) := by
  have bit (a : LongCode.Bit) : LongCode.cost a 1 = if a ≠ 1 then 1 else 0 := by
    by_cases z : a = 1 <;> simp [LongCode.cost,z]
  simp only [LongCode.Game.error,Directed.game,Mix.mean,bit,Finset.sum_boole,faults,
    Socket,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]

theorem arithmetic {l D e u : ℕ} (pos : 0 < l) (big : l ≤ n) (a : n ≤ D*l)
    (base : 1 < D) (b : e ≤ 2*u) :
    (e:ℚ) / l ≤ 24*(D:ℚ)^3 * ((u:ℚ) / ((n:ℚ)*(3*(D*D:ℕ)))/2) := by
  have l0 : (0:ℚ) < l := Nat.cast_pos.mpr pos
  have n0 : (0:ℚ) < n := Nat.cast_pos.mpr (pos.trans_le big)
  have d0 : (0:ℚ) < D := Nat.cast_pos.mpr (by omega)
  have z : (e:ℚ)*n ≤ 2*u*(D*(l:ℚ)) := by exact_mod_cast Nat.mul_le_mul b a
  rw [Nat.cast_mul,← div_mul_eq_div_div,← mul_div_assoc,div_le_div_iff₀ l0 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right z (show 0 ≤ 6*(D:ℚ)^2 by positivity),
    show 0 ≤ (D:ℚ)^3*u*l by positivity]

end CubicHP.Normalize
