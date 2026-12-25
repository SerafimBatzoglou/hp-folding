module

public import FccHP.ReductionWord

/-! Uniform powers dominating the alphabet and the geometric
neighborhoods at the reduction parameter r. -/
@[expose] public section
namespace FccHP.Graded
open Seven Coding Alphabet Tripartite
variable {r e P g j R T D h m a b k n : ℕ} {w : Word} {f : Fold w}

theorem rpos (big : Large r) : 0 < r := by have := big.lower; omega

theorem q_bound (big : Large r) : period (r^4) ≤ r^5 := by
  rw [pow_succ r 4,mul_comm]
  exact Nat.mul_le_mul_right _ (by have := big.lower; omega)

theorem m_bound (big : Large r) : cap (r^4)+1 ≤ r^6 := by
  have a : 1 ≤ r^4 := Nat.pow_pos (rpos big)
  have b : 15000 ≤ r^2 :=
    (show 15000 ≤ 4096^2 by decide).trans (Nat.pow_le_pow_left big.lower 2)
  have c := Nat.mul_le_mul_right (r^4) b
  rw [← pow_add,show 2+4 = 6 from rfl] at c
  unfold cap base period
  omega

theorem rad_bound (big : Large r) : radius (r^4) ≤ r^14 := by
  have h : 10^8 ≤ r^3 :=
    (show 10^8 ≤ 4096^3 by decide).trans (Nat.pow_le_pow_left big.lower 3)
  refine (Nat.mul_le_mul (Nat.mul_le_mul h (q_bound big))
    ((Nat.le_succ _).trans (m_bound big))).trans ?_
  rw [← pow_add,← pow_add]

theorem cube_bound (big : Large r) : (4*radius (r^4)+1)^3 ≤ r^45 := by
  have f := rad_bound big
  have h : 0 < r^14 := Nat.pow_pos (rpos big)
  have l : 5 ≤ r := by have := big.lower; omega
  have m := Nat.mul_le_mul_left (r^14) l
  have t : 4*radius (r^4)+1 ≤ r^15 := by rw [pow_succ r 14]; omega
  exact (Nat.pow_le_pow_left t 3).trans_eq (pow_mul r 15 3).symm

theorem tip_bound (big : Large r) : 12 * Fold.tipCost (cap (r^4)) ≤ r^15 := by
  have m := m_bound big
  have z : 0 < r^6 := Nat.pow_pos (rpos big)
  have h : cap (r^4) * (cap (r^4)+4) ≤ r^6*(4*r^6) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [show r^6*(4*r^6) = 4*r^12 by ring] at h
  have a : r^6 ≤ r^12 := Nat.pow_le_pow_right (rpos big) (by decide)
  have b : 300 ≤ r^3 := (show 300 ≤ r by have := big.lower; omega).trans (Nat.le_self_pow (by decide) _)
  have t := Nat.mul_le_mul_right (r^12) b
  rw [← pow_add,show 3+12 = 15 from rfl] at t
  unfold Fold.tipCost
  omega

theorem h_bound (big : Large r)
    (l : h ≤ 10*g*(limit (r^4) P*(cap (r^4)+1))) : h ≤ r^12*(g*P) := by
  have q : limit (r^4) P ≤ 3*(r^5*P) :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right P (q_bound big)))
  calc
    h ≤ 10*g*(3*(r^5*P)*r^6) := l.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul q (m_bound big)))
    _ = 30*(r^11*(g*P)) := by ring
    _ ≤ r*(r^11*(g*P)) := Nat.mul_le_mul_right _ (by have := big.lower; omega)
    _ = _ := by ring

end FccHP.Graded
