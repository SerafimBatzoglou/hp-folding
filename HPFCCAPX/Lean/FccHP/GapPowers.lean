module

public import FccHP.GapAllowance

/-! The analysis scales are chosen after the satisfiable threshold
is fixed. Neither scale enters the word or decoder. -/
@[expose] public section
namespace FccHP.Graded
open Seven Coding Alphabet Tripartite
variable {r e P g j R T D h m a b k n : ℕ} {w : Word} {f : Fold w}

def tailExp (e : ℕ) := 2500+20*e
def Y (r e : ℕ) := r^tailExp e
def K (r e : ℕ) := r^(50+e)
def W (r e : ℕ) := r^(1+e)
def localR (r e : ℕ) := r^(100+e)
def localT (r e : ℕ) := r^(600+5*e)

theorem scales (big : Large r) (e : ℕ) :
    10^12*radius (r^4) ≤ localR r e ∧ 100*localR r e ≤ localT r e := by
  have c : 10^12 ≤ r^4 :=
    (show 10^12 ≤ 4096^4 by decide).trans (Nat.pow_le_pow_left big.lower 4)
  have l : 100 ≤ r^1 := by rw [pow_one]; have := big.lower; omega
  constructor
  · refine (Nat.mul_le_mul c (rad_bound big)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (rpos big) (by omega)
  · refine (Nat.mul_le_mul_right _ l).trans ?_
    unfold localR localT
    rw [← pow_add]
    exact Nat.pow_le_pow_right (rpos big) (by omega)

theorem power_budget (big : Large r) (e : ℕ) :
    K r e * r^17 * localT r e ^ 3 ≤ Y r e ∧
    K r e * r^17 * localR r e ^ 4 ≤ localT r e ∧
    K r e * r^28 ≤ localR r e ∧
    20*K r e ≤ Y r e ∧
    24*W r e*r^45 ≤ K r e ∧
    1152*36*W r e ≤ Y r e := by
  have a : 20 ≤ r^1 := by rw [pow_one]; have := big.lower; omega
  have b : 24 ≤ r^1 := by rw [pow_one]; have := big.lower; omega
  have c : 1152*36 ≤ r^2 :=
    (show 1152*36 ≤ 4096^2 by decide).trans (Nat.pow_le_pow_left big.lower 2)
  refine ⟨?_,?_,?_,(Nat.mul_le_mul_right _ a).trans ?_,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)).trans ?_,(Nat.mul_le_mul_right _ c).trans ?_⟩ <;>
    simp only [K,W,localR,localT,Y,tailExp,← pow_mul,← pow_add] <;>
    apply Nat.pow_le_pow_right (rpos big) <;> omega

end FccHP.Graded
