module

public import FccHP.GraphRowPort

/-! Raw columns on the two sides of the network table. These pieces are completely independent of the old edge values. -/
@[expose] public section
namespace FccHP.GraphRow
open Iterate GraphTape Series Scan NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ} {S : Type} {C : Context S} {k b : ℕ}

def head (m N t : ℕ) :=
  unary.write N ++ (unary.write (Number.nodes m N t).size ++ unary.write (Number.arcs m N t).size)

def reading := (rows GraphTape.bit Number.symbol.size).write
  (fun j => Number.symbol.id.symm j 0)

def tail (m N t : ℕ) :=
  (List.ofFn fun j : Fin N => Format.unaries (port m N t j.val)).flatten ++
  (List.ofFn fun _ : Fin N => reading).flatten

def center (B : System N) :=
  (rows (finite B.vars) B.tests).write (fields B).1 ++
  ((rows (finite B.vars) B.tests).write (fields B).2.1 ++
   (rows (rows GraphTape.bit Materialize.pairs.size) B.tests).write (fields B).2.2.1)

theorem split (B : System N) (t : ℕ) :
    encode (B.step t) = head B.tests N t ++ center (B.step t) ++ tail B.tests N t := by
  unfold encode head center tail body
  simp only [Format.Field.prod,List.append_assoc]
  rw [Flat.rows (finite (B.step t).vars) N, Flat.rows (rows GraphTape.bit Number.symbol.size) N]
  rfl

variable {x y : S → ℕ}

theorem front (p : Num C 24 x) (q : Num C 24 y) (t : ℕ) :
    Series.Word C 33 54 (fun s => head (x s) (y s) t) := by
  have a := Series.unary (vertices p q t) (by decide)
  have b := Series.unary (edges p q t) (by decide)
  exact (Series.unary q (by decide)).append (a.append b (by decide)) (by decide)

theorem fixed (C : Context S) (u : Data) : Series.Word C 1 53 (fun _ => u) := by
  induction u using List.reverseRecOn with
  | nil => exact (empty C).widen (by decide) (by decide)
  | append_singleton a b ih => exact ih.append (literal C b) (by decide)

theorem back (p : Num C 24 x) (q : Num C 24 y) (t : ℕ) :
    Series.Word C 34 56 (fun s => tail (x s) (y s) t) := by
  have a := Series.Word.each q (fixed (C.child y) reading) (by decide)
  exact (ports p q t).append a (by decide)
end FccHP.GraphRow
