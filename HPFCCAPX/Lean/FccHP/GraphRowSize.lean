module

public import FccHP.GraphRowDivision

/-! The next system dimensions use variable arithmetic only on counts of nodes, tests and repetitions. All report and schedule sizes are fixed at a given scale. -/
@[expose] public section
namespace FccHP.GraphRow
open Iterate GraphTape Series Scan NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ} {S : Type} {C : Context S} {k b : ℕ}

variable {x y : S → ℕ}

theorem nodes (p : Num C 24 x) (q : Num C 24 y) :
    Num C 30 (fun s => (Number.node (x s) (y s)).size) :=
  (normal p q).add q

theorem tests (p : Num C 24 x) (q : Num C 24 y) (t : ℕ) :
    Num C 31 (fun s => (Number.tests (x s) (y s) t).size) := by
  let z := const C (Number.path (2*t)).size
  let v := const C (2*t-1)
  let a := const C t
  have main := (((normal p q).mul z).mul v).mul a
  have other := (q.mul ((division p q).add (const C 1))).mul (a.mul (z.mul v))
  exact (main.add other).widen (by decide)

def reports (t : ℕ) := Number.tags.report Number.symbol t

theorem vertices (p : Num C 24 x) (q : Num C 24 y) (t : ℕ) :
    Num C 32 (fun s => (Number.nodes (x s) (y s) t).size) := by
  let z := reports t
  have i := tests p q t
  have a := (nodes p q).mul (const C (z.arr Number.bit).size)
  have b := i.mul (const C ((z.prod z).arr Number.bit).size)
  have c := i.mul (const C z.schedule.size)
  exact (a.add b).add c

theorem edges (p : Num C 24 x) (q : Num C 24 y) (t : ℕ) :
    Num C 31 (fun s => (Number.arcs (x s) (y s) t).size) :=
  ((tests p q t).mul (const C (reports t).schedule.size)).mul (const C 4)
end FccHP.GraphRow
