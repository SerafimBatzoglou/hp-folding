module

public import FccHP.GapFront

/-! Include the sparser tips, compiler seeds and physical packet
neighborhoods, using exactly the rounded denominator in Family.Loss. -/
@[expose] public section
namespace FccHP.Graded
open Seven Coding Alphabet Tripartite
variable {r e P g j R T D h m a b k n : ℕ} {w : Word} {f : Fold w}

variable {A z : ℕ}

theorem tips (big : Large r) (r₁ : 0 < R)
    (budget : k*r^28 ≤ R) (count : h ≤ r^12*A)
    (bad : b*(2*(R/1000)+1) ≤ h*12*Fold.tipCost (cap (r^4))) : k*b ≤ A := by
  let d := 2*(R/1000)+1
  have l : R ≤ r*d := by
    have := Nat.mul_le_mul_right d big.lower
    unfold d at *
    omega
  rw [Nat.mul_assoc] at bad
  have u := bad.trans (Nat.mul_le_mul count (tip_bound big))
  apply Nat.le_of_mul_le_mul_right _ r₁
  calc
    _ ≤ k*b*(r*d) := Nat.mul_le_mul_left _ l
    _ = k*r*(b*d) := by ac_rfl
    _ ≤ k*r*(r^12*A*r^15) := Nat.mul_le_mul_left _ u
    _ = A*(k*r^28) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ budget

theorem thicken (big : Large r) (budget : 24*z*r^45 ≤ k)
    (fronts : k*a ≤ 2*(g*P)) (tips' : k*b ≤ g*P) (seeds : 20*k ≤ P)
    (bad : n ≤ (a+b+20*g)*(4*radius (r^4)+1)^3) :
    6*z*n ≤ g*P := by
  have seed : k*(20*g) ≤ g*P := by
    rw [show k*(20*g) = g*(20*k) by ring]
    exact Nat.mul_le_mul_left _ seeds
  have l : k*(a+b+20*g) ≤ 4*(g*P) := by rw [Nat.mul_add,Nat.mul_add]; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
  calc
    _ ≤ 4*(6*z*((a+b+20*g)*r^45)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (bad.trans (Nat.mul_le_mul_left _ (cube_bound big))))
    _ = 24*z*r^45*(a+b+20*g) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ budget).trans l

theorem packets (big : Large r) (lp : 2^(2*r) ≤ P) (sk : Y r e ≤ 2^r)
    (count : (hs w).card ≤ r^12*(g*P)) (loss : Y r e*f.deficit ≤ r^14*(g*P))
    (bad : Family.Loss (r^4) g (localR r e) (localT r e) f n) :
    6*W r e*n ≤ g*P := by
  obtain ⟨a,b,d,t,fat⟩ := bad
  obtain ⟨p,q,s,u,v,_⟩ := power_budget big e
  have pos : 0 < localR r e := Nat.pow_pos (rpos big)
  have l := front big (scales big e).2 pos p q loss count d
  have m := tips big pos s count t
  exact thicken big v l m (u.trans (sk.trans ((two_mono (by omega : r ≤ 2*r)).trans lp))) fat

end FccHP.Graded
