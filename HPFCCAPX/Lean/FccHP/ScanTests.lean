module

public import FccHP.ScanExpressions

/-! Translate the collision and contact tests to natural arithmetic. -/
@[expose] public section
namespace FccHP.Scan
open Format StepCode Protect
variable {w : Word} {u a : Data}

open Term
namespace Program

def zeroAt (x y : Fin 6) := eq (count x) (count y)
def oneAt (x y : Fin 6) :=
  either (eq (plus (count x) (num 1)) (count y)) (eq (plus (count y) (num 1)) (count x))

def collision := both (lt i j) (both (zeroAt 0 1) (both (zeroAt 2 3) (zeroAt 4 5)))

def adj :=
  either (both (zeroAt 0 1) (both (oneAt 2 3) (oneAt 4 5))) (either
    (both (zeroAt 2 3) (both (oneAt 0 1) (oneAt 4 5)))
    (both (zeroAt 4 5) (both (oneAt 0 1) (oneAt 2 3))))

def contact := both (bit false i) (both (bit false j) (both (lt (plus i (num 1)) j) adj))

variable (u a : Data) (e : Env)

theorem collision_eq :
    collision.eval u a e = flag (e 0 < e 1 ∧ same (counts a (e 0) (e 1 - e 0))) := by
  simp only [collision,both,lt,i,j,zeroAt,eq,eval,Op.apply,count_eq,flag_one,same]
  by_cases h : e 0 < e 1 <;> simp [flag,h]

theorem contact_eq :
    contact.eval u a e = flag (mark u a (e 0) (e 1)) := by
  simp only [contact,adj,both,either,lt,i,j,zeroAt,oneAt,plus,eq,eval,Op.apply,count_eq,
    flag_one,mark,close,apart,Bool.false_eq_true,↓reduceIte]
  by_cases h : e 0 + 1 < e 1 <;> simp [flag,h]

end Program

end FccHP.Scan
