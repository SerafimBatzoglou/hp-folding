module

public import FccHP.GapPackets

/-! Direct graded form of the graph-to-fold estimate in REDUCTION.
It holds for every admissible exponent on the same compiler output. -/
@[expose] public section
namespace FccHP.Graded
open Seven Coding Alphabet Tripartite
variable {r e P g j R T D h m a b k n : ℕ} {w : Word} {f : Fold w}

theorem combine (lp : 0 < P) (bad : 6*k*n ≤ g*P) (copies : 1152*D*k ≤ 2^r)
    (decoded : m*P*2^r ≤ 3*(n*2^r+192*D*g*P)) : k*m ≤ g := by
  apply Nat.le_of_mul_le_mul_right _ lp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^r)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  calc
    _ = 2*k*(m*P*2^r) := by ring
    _ ≤ 2*k*(3*(n*2^r+192*D*g*P)) := Nat.mul_le_mul_left _ decoded
    _ = 6*k*n*2^r + g*P*(1152*D*k) := by ring
    _ ≤ g*P*2^r + g*P*2^r :=
      Nat.add_le_add (Nat.mul_le_mul_right _ bad) (Nat.mul_le_mul_left _ copies)
    _ = _ := by ring

theorem transfer (big : Large r) (lg : 2^(2*r) ≤ g) (lp : 2^(2*r) ≤ P)
    (bound : D ≤ 36) (sk : Y r e ≤ 2^r) (fj : Y r e*j ≤ 4*g)
    (den : 0 < b) (ratio : Y r e*a ≤ 2*b)
    (letters : (hs w).card ≤ 10*g*(limit (r^4) P*(cap (r^4)+1)))
    (loss : b*f.deficit ≤ b*allowance r P g j + a*(24*(hs w).card))
    (bad : Family.Loss (r^4) g (localR r e) (localT r e) f n)
    (decoded : m*P*2^r ≤ 3*(n*2^r+192*D*g*P)) : W r e*m ≤ g := by
  have count := h_bound big letters
  have d := scaled_deficit big lg lp sk fj den ratio count loss
  have l := packets big lp sk count d bad
  have u := (power_budget big e).2.2.2.2.2
  have c := (Nat.mul_le_mul_right (W r e) (Nat.mul_le_mul_left 1152 bound)).trans (u.trans sk)
  exact combine ((Nat.pow_pos (by decide : 0 < 2)).trans_le lp) l c decoded

end FccHP.Graded
