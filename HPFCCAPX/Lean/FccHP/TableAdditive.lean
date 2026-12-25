module

public import FccHP.TableDerivative

/-! If the defect is below 1/6, the majority-corrected function
is additive at every pair, even at exceptional inputs. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {X : Type} [Fintype X] [AddCommGroup X]


omit [Fintype X] in
theorem telescope (f : X → Bit) (x y z : X) :
    diff f (x+y) z = diff f x (y+z) + diff f y z := by
  unfold diff
  rw [add_assoc]
  exact (sub_add_sub_cancel _ _ _).symm

theorem additive (f : X → Bit) (h : 6*defect f < 1) (x y : X) :
    correct f (x+y) = correct f x + correct f y := by
  by_contra ne
  let D := fun t z => err (diff f t z) (correct f t)
  have point (z) : 1 ≤ D (x+y) z + D x (y+z) + D y z := by
    have eq : diff f (x+y) z = correct f (x+y) → diff f x (y+z) = correct f x →
        diff f y z = correct f y → False := by
      intro a b c
      exact ne (by rw [← a,← b,← c,telescope])
    unfold D err
    split_ifs <;> norm_num
    tauto
  have t := avg_le point
  rw [avg_const,avg_add,avg_add] at t
  have p : avg (fun z => D x (y+z)) = avg (D x) := avg_equiv (Equiv.addLeft y) (D x)
  rw [p] at t
  have u (i : X) : avg (D i) ≤ 2*defect f := correction f i
  linarith only [t,u x,u y,u (x+y),h]

def map (f : X → Bit) (h : 6*defect f < 1) : X →+ Bit where
  toFun := correct f
  map_zero' := by
    have := additive f h 0 0
    simpa using this
  map_add' := additive f h

end FccHP.Table
