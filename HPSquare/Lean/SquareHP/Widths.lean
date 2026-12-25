module

public import SquareHP.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerical implications of the four width comparisons. Deriving the
    comparisons from the geometry is a separate step. -/
@[expose] public section
namespace SquareHP.Rails.Code

/-- x and y count interior columns and rows of the bounding box. -/
theorem perimeter {x y V P : ℤ} (side : 3 ≤ V) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (load : V^2 - V - 1 ≤ x*y) (walk : 4+2*(x+y) ≤ P) : 4*V < P := by
  by_contra! small
  have a : x+y ≤ 2*(V-1) := by omega
  have b := mul_self_le_mul_self (add_nonneg hx hy) a
  nlinarith [sq_nonneg (x-y)]

/-- The V on the inner row cannot be paid for by just one boundary mark.
    The other possible contribution is at most 3 times the largest width. -/
theorem both {w M V W P : ℤ} (lo : 249*w ≤ 1000*V) (hi : 1000*W ≤ 251*w)
    (margin : 1000*(4+2*M) < 243*w) (need : 4*V < P) :
    4 + 3*W + 2*M < P := by omega

def width (base scale v : ℤ) := base + scale*v

/-- The saved margin M is Nd. -/
def Fits (base M i o c : ℤ) : Prop :=
  4*width base (10*M) i < 4 + 3*width base (10*M) o + width base (10*M) c + 2*M

theorem one_sign {base M i o c : ℤ} (positive : 1 ≤ M) (fit : Fits base M i o c) :
    4*i ≤ 3*o+c := by
  by_contra! bad
  have a := mul_le_mul_of_nonneg_left (show 3*o+c+1 ≤ 4*i by omega)
    (show 0 ≤ 10*M by omega)
  unfold Fits width at fit
  linarith

theorem two_signs {base M i o c : ℤ} (positive : 1 ≤ M) (p : Fits base M i o c)
    (q : Fits base M (-i) (-o) (-c)) : 4*i = 3*o+c := by
  have := one_sign positive p
  have := one_sign positive q
  omega

theorem synchronize {base M i o c : ℤ} (positive : 1 ≤ M)
    (p : Fits base M i o c) (q : Fits base M (-i) (-o) (-c))
    (u : Fits base M (i^2) (o^2) (c^2)) (v : Fits base M (-(i^2)) (-(o^2)) (-(c^2))) :
    i = o ∧ i = c := by
  have h := two_signs positive p q
  have k := two_signs positive u v
  have e : 3*(o-i)^2 + (c-i)^2 = 0 := by
    calc
      _ = (3*o^2+c^2-4*i^2) - 2*i*(3*o+c-4*i) := by ring
      _ = 0 := by rw [← h,← k]; ring
  have a := sq_nonneg (o-i)
  have b := sq_nonneg (c-i)
  have r : (o-i)^2 = 0 := by omega
  have s : (c-i)^2 = 0 := by omega
  have := sq_eq_zero_iff.mp r
  have := sq_eq_zero_iff.mp s
  omega

end SquareHP.Rails.Code
