module

public import FccHP.ScanTests

/-! Two outer loops sum all collision and all contact indicators. -/
@[expose] public section
namespace FccHP.Scan
open Format StepCode Protect
variable {w : Word} {u a : Data}

open Term
namespace Program

def grid (z : Term) := loop 0 (len false) (loop 1 (len false) z)

variable (u a : Data) (e : Env)

theorem grid_eq (z : Term) :
    (grid z).eval u a e = ∑ x : Fin u.length, ∑ y : Fin u.length,
      z.eval u a (Function.update (Function.update e 0 x.val) 1 y.val) := rfl

theorem no_collision :
    (grid collision).eval u a e = 0 ↔ distinct u.length a := by
  simp only [grid_eq,Finset.sum_eq_zero_iff,
    Finset.mem_univ,forall_const,collision_eq,flag_zero]
  simp [Function.update,distinct]

theorem contacts :
    (grid contact).eval u a e = pairs u.length u a := by
  simp only [grid_eq,contact_eq]
  simp [Function.update,pairs,flag]

def legal := both (eq (len true) (times (op .sub (len false) (num 1)) (num 4)))
  (eq (grid collision) (num 0))

theorem accepted : legal.eval u a e = 1 ↔ a.length = (u.length-1)*4 ∧ distinct u.length a := by
  simp only [legal,both,eq,times,eval,Op.apply,flag_one,Bool.false_eq_true,↓reduceIte,no_collision]

end Program

end FccHP.Scan
