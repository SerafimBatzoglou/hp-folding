module

public import FccHP.TableAdditive

/-! The complement check forces the corrected additive map to send
one to one. Only uniform marginals are compared. -/
@[expose] public section
namespace FccHP.Table
open Expander
theorem same_shift (a x y : Bit) : err (a+x) (a+y) = err x y := by simp [err]

theorem same_shift' (x y a : Bit) : err (x+a) (y+a) = err x y := by simp [err]

theorem binary (op : Bit → Bit → Bit) (a b c d : Bit) :
    err (op a b) (op c d) ≤ err a c + err b d := by
  by_cases e : a = c
  · subst c
    by_cases g : b = d
    · simp [g,err]
    rw [show err a a = 0 by simp [err],show err b d = 1 from ite_eq_right g,zero_add]
    unfold err
    split <;> norm_num
  rw [show err a c = 1 from ite_eq_right e]
  exact (show err _ _ ≤ 1 by unfold err; split <;> norm_num).trans (le_add_of_nonneg_right (err_nonneg _ _))

variable {X : Type} [Fintype X] [Ring X]

def complement (f : X → Bit) := avg (fun x => err (f (x+1)) (f x+1))

theorem correct_one (f : X → Bit) (h : defect f < 1/64) (g : complement f < 1/64) :
    correct f 1 = 1 := by
  by_contra bad
  let d := fun x => err (correct f x) (f x)
  have p (x) : 1 ≤ d (x+1) + (err (f (x+1)) (f x+1) + d x) := by
    have a := err_triangle (correct f (x+1)) (f (x+1)) (correct f x+1)
    rw [additive f (by linarith) x 1,same_shift,show err (correct f 1) 1 = 1 from ite_eq_right bad] at a
    have b := err_triangle (f (x+1)) (f x+1) (correct f x+1)
    rw [same_shift',err_comm (f x)] at b
    unfold d
    rw [additive f (by linarith) x 1]
    exact a.trans (add_le_add le_rfl b)
  have s := avg_le p
  rw [avg_const,avg_add,avg_add] at s
  have e : avg (fun x => d (x+1)) = avg d := avg_equiv (Equiv.addRight _) d
  rw [e] at s
  change 1 ≤ avg d + (complement f + avg d) at s
  have t : avg d ≤ 2*defect f := distance f
  linarith

end FccHP.Table
