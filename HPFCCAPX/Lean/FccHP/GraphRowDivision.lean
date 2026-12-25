module

public import FccHP.GraphTapeMachine

/-! Count positive multiples of a variable divisor. A zero divisor gives zero, including on malformed input. -/
@[expose] public section
namespace FccHP.GraphRow
open Iterate GraphTape Series Scan NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ} {S : Type} {C : Context S} {k b : ℕ}

variable {x y : S → ℕ}

theorem division (p : Num C k x) (q : Num C b y) :
    Num C (max (max k b) 2+4) (fun s => x s / y s) := by
  have e := ((index C x).add (const _ 1)).mul (q.lift x)
  have z := p.sum (e.le (p.lift x))
  refine ((z.mul ((const C 0).lt q)).widen (by omega :
    _ ≤ max (max k b) 2+4)).congr ?_
  intro s
  by_cases h : 0 < y s
  · rw [show Scan.flag (0 < y s) = 1 from ite_eq_left h,mul_one]
    exact quotient (x s) h
  simp [show y s = 0 by omega,Scan.flag]

theorem normal (p : Num C 24 x) (q : Num C 24 y) :
    Num C 30 (fun s => Normalize.count (x s) (y s)) := by
  have w := (division p q).add (const C 1)
  exact (p.mul (const C 2)).add (q.mul w)
end FccHP.GraphRow
