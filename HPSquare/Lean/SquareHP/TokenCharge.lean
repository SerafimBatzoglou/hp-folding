module

public import SquareHP.Assignment
import Mathlib.Tactic.Ring

/-! Isolate the label-dependent terms in a five-group lane. Their
    difference factors without a term proportional to Z times the
    label change. This cancellation is essential on lanes 1 and 3. -/
@[expose] public section
namespace SquareHP.Strip

def loadTerm (row : ℕ) (r : ℤ) : ℤ :=
  if row = 2 then 0 else if row = 1 ∨ row = 3 then 2*r^2 else 8*r

def tokenCharge (Z L t : ℤ) (row : ℕ) :=
  let r := tokenRad Z L t
  (∑ j ∈ Finset.range 5, loadTerm row (r j)) +
    (∑ j ∈ Finset.range 4, (r j+r (j+1)))

def slope (L x y : ℤ) (row : ℕ) : ℤ :=
  if row = 2 then 5 else if row = 1 ∨ row = 3 then 5+4*L+1330*(x+y) else 21

theorem charge_formula (Z L t : ℤ) (row : ℕ) (even : t % 2 = 0) :
    tokenCharge Z L t row =
      94*Z+5*t-2*L +
        (if row = 2 then 0
         else if row = 1 ∨ row = 3 then
           2*(2*(13*Z-L)^2 + 2*(11*Z)^2 + (12*Z)^2 + 2*L*t + 665*t^2)
         else 8*(60*Z+2*t-2*L)) := by
  norm_num [tokenCharge,Finset.sum_range_succ,loadTerm,tokenRad]
  generalize h : t/2 = u
  rw [show t = 2*u by omega]
  split_ifs <;> ring

theorem charge_diff (Z L x y : ℤ) (row : ℕ) (u : x % 2 = 0) (v : y % 2 = 0) :
    tokenCharge Z L x row - tokenCharge Z L y row = (x-y)*slope L x y row := by
  rw [charge_formula _ _ _ _ u,charge_formula _ _ _ _ v]
  unfold slope
  split_ifs <;> ring

end SquareHP.Strip
