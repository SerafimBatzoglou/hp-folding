module

public import FccHP.GapSizes

/-! Control the returned deficit on the scale k. For the chosen
threshold, 1/k is the weight of the following threshold. -/
@[expose] public section
namespace FccHP.Graded
open Seven Coding Alphabet Tripartite
variable {r e P g j R T D h m a b k n : ℕ} {w : Word} {f : Fold w}

theorem twice (r : ℕ) : 2^r*2^r = 2^(2*r) := by rw [← pow_add,two_mul]

theorem root_small (lg : 2^(2*r) ≤ g) (sk : k ≤ 2^r) : k*Nat.sqrt g ≤ g := by
  have u : k*k ≤ g := (Nat.mul_le_mul sk sk).trans (by rw [twice]; exact lg)
  have l : k ≤ Nat.sqrt g := Nat.le_sqrt.mpr u
  exact (Nat.mul_le_mul_right _ l).trans (Nat.sqrt_le g)

theorem scaled_allowance (big : Large r) (lg : 2^(2*r) ≤ g) (lp : 2^(2*r) ≤ P)
    (sk : k ≤ 2^r) (fj : k*j ≤ 4*g) :
    k*allowance r P g j ≤ r^13*(g*P) := by
  have q := q_bound big
  have m := (Nat.le_succ _).trans (m_bound big)
  have a : k*(j+Nat.sqrt g) ≤ 5*g := by rw [Nat.mul_add]; have := root_small lg sk; omega
  have b := sk.trans ((two_mono (by omega : r ≤ 2*r)).trans lp)
  have c : k*g ≤ g*P := by rw [mul_comm]; exact Nat.mul_le_mul_left _ b
  have t : r^6 ≤ r^11 := Nat.pow_le_pow_right (rpos big) (by decide)
  have z : 1200000 ≤ r^2 :=
    (show 1200000 ≤ 4096^2 by decide).trans (Nat.pow_le_pow_left big.lower 2)
  calc
    _ = 200000*(k*(j+Nat.sqrt g)*(period (r^4)*P)*cap (r^4) + k*g*cap (r^4)) := by
      unfold allowance; ring
    _ ≤ 200000*(5*g*(r^5*P)*r^6 + g*P*r^11) := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul a (Nat.mul_le_mul_right _ q)) m) (Nat.mul_le_mul c (m.trans t)))
    _ = 1200000*(r^11*(g*P)) := by ring
    _ ≤ r^2*(r^11*(g*P)) := Nat.mul_le_mul_right _ z
    _ = _ := by ring

theorem scaled_deficit (big : Large r) (lg : 2^(2*r) ≤ g) (lp : 2^(2*r) ≤ P)
    (sk : k ≤ 2^r) (fj : k*j ≤ 4*g) (den : 0 < b) (ratio : k*a ≤ 2*b)
    (count : h ≤ r^12*(g*P))
    (loss : b*m ≤ b*allowance r P g j + a*(24*h)) :
    k*m ≤ r^14*(g*P) := by
  have l : h ≤ r^13*(g*P) :=
    count.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (rpos big) (by decide)))
  apply Nat.le_of_mul_le_mul_left _ den
  calc
    _ = k*(b*m) := by ac_rfl
    _ ≤ k*(b*allowance r P g j+a*(24*h)) := Nat.mul_le_mul_left _ loss
    _ = b*(k*allowance r P g j) + k*a*(24*h) := by ring
    _ ≤ b*(r^13*(g*P)) + 2*b*(24*(r^13*(g*P))) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (scaled_allowance big lg lp sk fj))
        (Nat.mul_le_mul ratio (Nat.mul_le_mul_left _ l))
    _ = 49*(b*(r^13*(g*P))) := by ring
    _ ≤ r*(b*(r^13*(g*P))) := Nat.mul_le_mul_right _ (by have := big.lower; omega)
    _ = _ := by ring

end FccHP.Graded
