module

public import FccHP.ScanPolynomial

/-! Translate the displacement counters to bounded sums, including the four-bit indexing convention. -/
@[expose] public section
namespace FccHP.Scan
open Format StepCode Protect
variable {w : Word} {u a : Data}

open Term
namespace Program

def plus := Term.op Op.add
def times := Term.op Op.mul
def eq := Term.op Op.eq
def lt := Term.op Op.lt
def both := Term.op Op.both
def either := Term.op Op.either

theorem flag_one (p : Prop) [Decidable p] : flag p = 1 ↔ p := by simp [flag]
theorem flag_zero (p : Prop) [Decidable p] : flag p = 0 ↔ ¬p := by simp [flag]

def i := reg 0
def j := reg 1
def k := reg 2

def which :=
  let base := times (plus i k) (num 4)
  let read := fun t => bit true (plus base (num t))
  plus (plus (plus (read 0) (times (num 2) (read 1))) (times (num 4) (read 2)))
    (times (num 8) (read 3))

def increment (d : Fin 6) :=
  let atCode := fun t => eq which (num (codes d t))
  either (either (either (atCode 0) (atCode 1)) (atCode 2)) (atCode 3)

def count (d : Fin 6) := loop 2 (op .sub j i) (increment d)

variable (u a : Data) (e : Env)

theorem which_eq : which.eval u a e = index a (e 0 + e 2) := by
  simp [which,plus,times,i,k,eval,Op.apply,index]

theorem increment_eq (d : Fin 6) :
    (increment d).eval u a e = hit d (index a (e 0 + e 2)) := by
  simp only [increment,either,eq,eval,Op.apply,which_eq,flag_one,or_assoc]
  rfl

theorem count_eq (d : Fin 6) :
    (count d).eval u a e = counts a (e 0) (e 1 - e 0) d := by
  simp only [count,eval,i,j,Op.apply,increment_eq]
  simp [Function.update,counts]
  exact Fin.sum_univ_eq_sum_range (fun x => hit d (index a (e 0 + x))) _

end Program

end FccHP.Scan
