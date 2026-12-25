module

public import FccHP.GraphRowAssemble

/-! Each group of four edges uses one shared tuple vertex as the left endpoint. -/
@[expose] public section
namespace FccHP.GraphRow
open Iterate GraphTape Series Scan NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ} {S : Type} {C : Context S} {k b : ℕ}

def base (m N t : ℕ) :=
  (Number.slot (Number.node m N) (Number.tests m N t) (reports t)).size

def lhs (m N t : ℕ) :=
  (List.ofFn fun j : Fin (Number.arcs m N t).size =>
    Format.unaries (base m N t + j.val/4)).flatten

theorem left_eq (B : System N) (t : ℕ) (j : Fin (B.step t).tests) :
    ((B.step t).src.graph.left j).val = base B.tests N t + j.val/4 := by
  let a := (Number.tests B.tests N t).prod (reports t).schedule
  let i := (finProdFinEquiv (m := a.size) (n := 4)).symm j
  change base B.tests N t + (a.id (a.id.symm i.1)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

def left (t : ℕ) (a : Data) := lhs (checks a) (inputs a) t

theorem leftPart (B : System N) (t : ℕ) :
    (rows (finite (B.step t).vars) (B.step t).tests).write (fields (B.step t)).1 =
      left t (encode B) := by
  rw [left,(exact_dims B).1,(exact_dims B).2,lhs,Flat.rows]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  exact congrArg Format.unaries (left_eq B t j)

theorem leftMachine (t : ℕ) : Nonempty (TM0ComputableInPolyTime id id (left t)) := by
  obtain ⟨p,q⟩ := dimensions home
  let z := reports t
  have a := (nodes p q).mul (const home (z.arr Number.bit).size)
  have b := (tests p q t).mul (const home ((z.prod z).arr Number.bit).size)
  let M := fun s => (Number.arcs (checks (home.a s)) (inputs (home.a s)) t).size
  have w := ((a.add b).lift M).add ((index home M).divConst (show 0 < 4 by decide))
  have d := Series.Word.each (edges p q t) (Series.unary w (by decide)) (by decide)
  obtain ⟨f⟩ := Series.compile (F := fun x => left t x.2) d (by decide) (by decide)
  exact ⟨f.unary⟩
end FccHP.GraphRow
