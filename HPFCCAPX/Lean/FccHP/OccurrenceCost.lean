module

public import FccHP.OccurrenceSelect

/-! Compile the owner, multiplicity, occurrence rank and inverse rank as bounded sums with fixed scratch space. -/
@[expose] public section
namespace FccHP.Occurrence
open GraphTape (encode)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data Field unary rows finite)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

theorem repsCost (C : Context S) : Num C 10 (fun s => reps (C.a s)) :=
  ((GraphRow.division (size C).2.2 (size C).1).add (const C 1))

theorem totalCost (C : Context S) : Num C 12 (fun s => total (C.a s)) :=
  ((size C).2.2.mul (const C 2)).add ((size C).1.mul (repsCost C))

variable {I J : S → ℕ}

theorem ownerCost (p : Num C k I) :
    Num C (max 20 (k+11)) (fun s => owner (C.a s) (I s)) := by
  have q := p.divConst (by decide : 0 < 2)
  have h := (size C).2.2.mul (const C 2)
  have f := (p.modConst (by decide : 0 < 2)).eq (const C 0)
  have w := f.choose ((leftCost q).widen (show _ ≤ max 11 (k+9) by omega))
    ((rightCost q).widen (by omega))
  have r := inputCost (GraphRow.division (p.sub h) (repsCost C))
  exact ((p.lt h).choose (w.widen (show _ ≤ max 19 (k+10) by omega))
    (r.widen (by omega))).widen (by omega)

theorem seenCost (p : Num C k I) (q : Num C b J) :
    Num C (max 22 (max (k+3) (b+4))) (fun s => seen (C.a s) (I s) (J s)) := by
  let M := fun s => total (C.a s)
  have i := index C M
  have g := (ownerCost i).eq (p.lift M)
  exact ((totalCost C).sum (g.mul (i.lt (q.lift M)))).widen (by omega)

theorem copiesCost (p : Num C k I) :
    Num C (max 22 (k+3)) (fun s => copies (C.a s) (I s)) :=
  (seenCost p (totalCost C)).widen (by omega)

theorem selectCost (p : Num C k I) (q : Num C b J) :
    Num C (max 25 (max (k+6) (b+4))) (fun s => select (C.a s) (I s) (J s)) := by
  let M := fun s => total (C.a s)
  have i := index C M
  have g := (ownerCost i).eq (p.lift M)
  have h := (seenCost (p.lift M) i).eq (q.lift M)
  exact ((totalCost C).sum ((g.mul h).mul i)).widen (by omega)
end FccHP.Occurrence
