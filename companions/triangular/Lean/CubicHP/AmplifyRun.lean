module

public import CubicHP.Amplifier

/-! Compose reverse maps in the opposite order to the instance maps.
    The one-step threshold condition propagates backwards. -/
@[expose] public section
namespace CubicHP.Amplify

namespace Amplifier
variable {R C : ℕ} (A : Amplifier R C) (P : Problem)

def run : ℕ → Step P
  | 0 => ⟨P,id⟩
  | j+1 => let t := run j
           let u := A.step t.out
           ⟨u.out,t.back ∘ u.back⟩

theorem perfect (yes : P.Sat) (j : ℕ) : (A.run P j).out.Sat := by
  induction j with
  | zero => exact yes
  | succ j ih => exact A.complete _ ih

theorem count (j : ℕ) : (A.run P j).out.rows ≤ C^j * P.rows := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact (A.growth _).trans (Nat.mul_le_mul_left _ ih)

theorem bound (j : ℕ) : (A.run P (j+1)).out.vars ≤ C^(j+1) * P.rows := by
  rw [Nat.pow_succ',Nat.mul_assoc]
  exact (A.space _).trans (Nat.mul_le_mul_left _ (A.count P j))

theorem one_pass (yes : P.Sat) (y : (A.step P).out.State)
    (few : R*(A.step P).out.errors y < (A.step P).out.rows) :
    R * P.errors ((A.step P).back y) < P.rows := by
  have h := A.contracts P yes y few
  have drop : P.errors ((A.step P).back y) * (A.step P).out.rows ≤
      (A.step P).out.errors y * P.rows := (Nat.mul_le_mul_right _ (by omega)).trans h
  apply Nat.lt_of_mul_lt_mul_right (a := (A.step P).out.rows)
  rw [Nat.mul_assoc,Nat.mul_comm P.rows]
  exact ((Nat.mul_le_mul_left R drop).trans_eq
    (Nat.mul_assoc R _ _).symm).trans_lt (Nat.mul_lt_mul_of_pos_right few P.pos)

end Amplifier

end CubicHP.Amplify
