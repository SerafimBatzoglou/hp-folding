module

public import FccHP.GraphRowEnds

/-! Read a unary field at a computed offset in the second component. All offsets and truncation rules are total. -/
@[expose] public section
namespace FccHP.GraphRow
open Iterate GraphTape Series Scan NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ} {S : Type} {C : Context S} {k b : ℕ}

def fieldSize (a : Data) (r : ℕ) := Keep.cut (a.drop r)
def next (a : Data) (r : ℕ) := r + fieldSize a r
def field (a : Data) (r : ℕ) := fieldSize a r - 1

variable {r : S → ℕ}

theorem parse (o : Num C k r) :
    Num C (k+6) (fun s => fieldSize (C.a s) (r s)) := by
  let M := fun s => (C.a s).length - r s
  let N := fun z : Index M => z.2.val+1
  have z := (lengths C).2.sub o
  have b := (index C M).add (const _ 1)
  have j := ((o.lift M).lift N).add (index (C.child M) N)
  have v := b.sum (j.read true)
  have h := (z.sum (v.eq b)).add (const C 1)
  refine (h.widen (by omega : _ ≤ k+6)).congr ?_
  intro s
  have e (u : Data) {m : ℕ} (h : u.length = m) :
      Keep.cut u = (∑ i : Fin m, Scan.flag (Keep.ones u (i.val+1) = i.val+1))+1 := by
    subst m
    rfl
  rw [fieldSize,e _ List.length_drop]
  simp only [Keep.ones,Scan.cell,List.getElem?_drop,Context.child,↓reduceIte]

theorem skip (o : Num C k r) :
    Num C (k+7) (fun s => next (C.a s) (r s)) :=
  (o.add (parse o)).widen (by omega)

theorem value (o : Num C k r) :
    Num C (k+6) (fun s => field (C.a s) (r s)) :=
  ((parse o).sub (const C 1)).widen (by omega)

def inputs (a : Data) := field a 0
def checks (a : Data) := field a (next a (next a 0))

theorem dimensions (C : Context S) :
    Num C 24 (fun s => checks (C.a s)) ∧ Num C 24 (fun s => inputs (C.a s)) :=
  ⟨(value (skip (skip (const C 0)))).widen (by decide),
   (value (const C 0)).widen (by decide)⟩
end FccHP.GraphRow
