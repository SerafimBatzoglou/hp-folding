module

public import FccHP.GraphRowPredicate

/-! The remaining queries per group are the four slot addresses and the sixteen acceptance bits. The wrapper supplies every other bit of the graph. -/
@[expose] public section
namespace FccHP.GraphRow
open Iterate GraphTape Series Scan NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ} {S : Type} {C : Context S} {k b : ℕ}

def slots (m N t : ℕ) :=
  Number.slot (Number.node m N) (Number.tests m N t) (reports t)

def target (B : System N) (t : ℕ) (i : Fin (checksNum B.tests N t).size) (j : Fin 4) :=
  let g := Compare.network B.src Iterate.binary t
  let p := Compare.pins Table.Symbol B.tests N t Iterate.binary
  (slots B.tests N t).id
    ((g.issue p ((checksNum B.tests N t).id.symm i)).atBit j)

def addresses (B : System N) (t : ℕ) :=
  let n := (checksNum B.tests N t).size
  (List.ofFn fun j : Fin (n*4) =>
    let y := finProdFinEquiv.symm j
    Format.unaries (target B t y.1 y.2).val).flatten

theorem rightPart (B : System N) (t : ℕ) :
    (rows (finite (B.step t).vars) (B.step t).tests).write (fields (B.step t)).2.1 =
      addresses B t := by
  rw [Flat.rows]
  rfl

theorem reduce (B : System N) (t : ℕ) :
    center (B.step t) = left t (encode B) ++ (addresses B t ++ expand (mask B t)) := by
  rw [center,leftPart,rightPart,expanded]

def queries (t : ℕ) (r c : Data → Data) :=
  ∀ (n : ℕ) (B : System n), 0 < n → n ≤ B.tests →
    r (encode B) = addresses B t ∧ c (encode B) = mask B t

theorem amplification (pos : 0 < t) {r c : Data → Data}
    (a : TM0ComputableInPolyTime id id r) (b : TM0ComputableInPolyTime id id c)
    (h : queries t r c) :
    Nonempty (TM0ComputableInPolyTime GraphTape.input id (GraphTape.output t)) := by
  obtain ⟨e⟩ := machineExpand
  obtain ⟨l⟩ := leftMachine t
  obtain ⟨w⟩ := join a (b.comp e)
  obtain ⟨p⟩ := join l w
  refine amplify pos p ?_
  intro n B g z
  simp only [reduce,(h n B g z).1,Function.comp_apply,(h n B g z).2]
end FccHP.GraphRow
