module

public import FccHP.KeyBoundary
public import Mathlib.Tactic.Ring

/-! An absolute constant in FINITE, uniform in the graph and
packet parameters. The square may have one extra row and column. -/
@[expose] public section
namespace FccHP.Stack
variable {N g s M j b a : ℕ}

theorem area (hg : 0 < g) :
    (side g+2)*(7*side g+2) ≤ 7*g+64*Nat.sqrt g := by
  have h := side_bounds g
  have one : 0 < Nat.sqrt g := by
    by_contra e
    have d : side g = 1 := by unfold side; omega
    rw [d] at h
    omega
  rw [show (side g+2)*(7*side g+2) = 7*(side g*side g)+16*side g+4 by ring]
  have e : side g = Nat.sqrt g+1 := rfl
  omega

theorem hole_count (hg : 0 < g) (sm : s ≤ g) (J : Keys) (vol : s*(N*7) ≤ J.card) :
    (N+2)*((side g+2)*(7*side g+2)) - J.card ≤
      (7*(g-s)+64*Nat.sqrt g)*N+142*g := by
  have d := Nat.sqrt_le_self g
  have a := area hg
  have l : (side g+2)*(7*side g+2) ≤ 71*g := by omega
  apply Nat.sub_le_iff_le_add.mpr
  rw [Nat.add_mul]
  calc
    _ ≤ N*(7*g+64*Nat.sqrt g)+2*(71*g) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ l)
    _ = (7*(g-s)+64*Nat.sqrt g)*N+142*g+s*(N*7) := by
      conv_lhs =>
        arg 1
        arg 2
        arg 1
        rw [← Nat.sub_add_cancel sm]
      ring
    _ ≤ _ := Nat.add_le_add_left vol _

theorem cost_total (cp : 0 < M) (bound : b ≤ ((7*j+64*Nat.sqrt g)*N+142*g)*27)
    (spare : a ≤ j*3) :
    24*((b+a*(3*N/2))*(M+1)) ≤
      200000*((j+Nat.sqrt g)*N*M + g*M) := by
  have m : b + a*(3*N/2) ≤ 4000*((j+Nat.sqrt g)*N+g) := by
    calc
      _ ≤ ((7*j+64*Nat.sqrt g)*N+142*g)*27+j*3*(3*N) :=
        Nat.add_le_add bound (Nat.mul_le_mul spare (by omega))
      _ = 198*(j*N)+1728*(Nat.sqrt g*N)+3834*g := by ring
      _ ≤ _ := by rw [Nat.add_mul]; omega
  calc
    _ ≤ 24*(4000*((j+Nat.sqrt g)*N+g)*(2*M)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul m (by omega))
    _ = 192000*((j+Nat.sqrt g)*N*M + g*M) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end FccHP.Stack
