module

public import FccHP.GapPowers

/-! Two contributions to the front alignment exception count.
Work with cleared denominators throughout. -/
@[expose] public section
namespace FccHP.Graded
open Seven Coding Alphabet Tripartite
variable {r e P g j R T D h m a b k n : ℕ} {w : Word} {f : Fold w}

variable {y A : ℕ}

theorem dirty (big : Large r) (rt : 100*R ≤ T) (t : 0 < T)
    (budget : k*r^17*T^3 ≤ y) (loss : y*m ≤ r^14*A) :
    k*(m*(2*R+200*T+211)^3) ≤ A := by
  have u : 2*R+200*T+211 ≤ r*T := by
    have := Nat.mul_le_mul_right T big.lower
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (rpos big) : 0 < r^14)
  calc
    _ ≤ r^14*(k*(m*(r*T)^3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u 3)))
    _ = k*r^17*T^3*m := by ring
    _ ≤ y*m := Nat.mul_le_mul_right _ budget
    _ ≤ _ := loss

theorem misaligned (big : Large r) (r₁ : 0 < R)
    (budget : k*r^17*R^4 ≤ T) (count : h ≤ r^12*A) :
    k*(288*(h*(24*R+13))*(2*R+1)^3) ≤ A*T := by
  have u := Nat.mul_le_mul_right R big.lower
  have l : 288 ≤ r := by have := big.lower; omega
  have a : 24*R+13 ≤ r*R := by omega
  have b : 2*R+1 ≤ r*R := by omega
  calc
    _ ≤ k*(r*(r^12*A*(r*R))*(r*R)^3) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul l (Nat.mul_le_mul count a)) (Nat.pow_le_pow_left b 3))
    _ = A*(k*r^17*R^4) := by ring
    _ ≤ A*T := Nat.mul_le_mul_left _ budget

theorem front (big : Large r) (rt : 100*R ≤ T) (r₁ : 0 < R)
    (dirtyBudget : k*r^17*T^3 ≤ y) (cleanBudget : k*r^17*R^4 ≤ T)
    (loss : y*m ≤ r^14*A) (count : h ≤ r^12*A)
    (bad : a*(T+1) ≤ m*(2*R+200*T+211)^3*(T+1) + 288*(h*(24*R+13))*(2*R+1)^3) :
    k*a ≤ 2*A := by
  have d := dirty big rt (by omega) dirtyBudget loss
  have c := misaligned big r₁ cleanBudget count
  have l := Nat.mul_le_mul_left k bad
  rw [← Nat.mul_assoc k a, Nat.mul_add k,← Nat.mul_assoc k _ (T+1)] at l
  apply Nat.le_of_mul_le_mul_right _ (show 0 < T+1 by omega)
  exact l.trans ((Nat.add_le_add (Nat.mul_le_mul_right _ d)
    (c.trans (Nat.mul_le_mul_left _ (show T ≤ T+1 by omega)))).trans_eq (by ring))

end FccHP.Graded
