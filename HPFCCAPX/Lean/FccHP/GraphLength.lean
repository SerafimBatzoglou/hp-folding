module

public import FccHP.GraphPacking

/-! A quadratic word length bound in the number of vertices and
edges. All dependence on the base parameter is in the coefficient. -/
@[expose] public section
namespace FccHP.Tripartite
open Seven Coding Alphabet
variable {r n g P : ℕ}

def wordCoeff (r : ℕ) : ℕ :=
  10 * (3 * (period (r^4) * (2^(2*r))) * (2*cap (r^4)+1) +
    10^5 * (1 + period (r^4) * (2^(2*r)) * cap (r^4) + 100))

theorem word_length_bound (c : Family (r^4) P g) (big : Large r)
    (count : P ≤ max (2^(2*r)) n) :
    (c.word big.bits_pos).length ≤ wordCoeff r * (n+g+1)^2 := by
  let m := n+g+1
  let B := 2^(2*r)
  let u := period (r^4)
  let v := cap (r^4)
  have gm : g ≤ 1*m := by dsimp [m]; omega
  have one : 100 ≤ 100*m := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have pm : P ≤ B*m := count.trans (max_le
    (Nat.le_mul_of_pos_right B (Nat.succ_pos _))
    ((show n ≤ m by dsimp [m]; omega).trans (Nat.le_mul_of_pos_left m (Nat.pow_pos (by decide)))))
  have block : limit (r^4) P ≤ 3*(u*B)*m := by
    refine (Nat.div_le_self _ _).trans ?_
    rw [Nat.mul_assoc 3 (u*B) m,Nat.mul_assoc u B m]
    exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left u pm)
  have gap : spacing (r^4) P g-1 ≤ 10^5*(1+u*B*v+100)*m := by
    refine (Nat.sub_le _ _).trans ?_
    rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul,show u*B*v*m = u*(B*m)*v by ring]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add gm
      (Nat.mul_le_mul_right v (Nat.mul_le_mul_left u pm))) one)
  refine (c.bounds big.bits_pos).1.trans ?_
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left 10 gm)
    (Nat.add_le_add (Nat.mul_le_mul_right (2*v+1) block) gap)).trans ?_
  change _ ≤ 10*(3*(u*B)*(2*v+1)+10^5*(1+u*B*v+100))*m^2
  exact le_of_eq (by ring)

theorem numbered_length (G : Tripartite (Fin n) g) (big : Large r) (tower : Stages r) :
    ((G.family (numberedCode big tower n)).word big.bits_pos).length ≤
      wordCoeff r * (n+g+1)^2 :=
  word_length_bound _ big (packet_upper big n)

end FccHP.Tripartite
