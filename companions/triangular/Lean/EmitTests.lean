import CubicHP

/-! Export the concrete clauses for small truth tables and a
    separate repeated-variable formula with two triangle expanders. -/
open CubicHP CubicHP.Clause

private def clauses {l m : ℕ} (F : Formula l m) : IO Unit := do
  IO.println s!"clauses {l} {m}"
  for c in List.finRange l do
    let row := (List.finRange 3).map fun i => s!"{(F.var (c,i)).val} {(F.sign (c,i)).val}"
    IO.println (String.intercalate " " row)

private def truthTable (k mask : ℕ) : Constraint.Tests 1 k k :=
  ⟨fun _ j => j,fun _ a => mask.testBit (finFunctionFinEquiv a).val⟩

private def repeated : Formula 2 2 :=
  ⟨fun i => if i.1 = 0 then 0 else 1, fun i => if i.2 = 1 then 1 else 0⟩

private def triangles : Edges repeated 6 where
  src i := Edges.index.symm i
  dst i := let p : Occ 2 := Edges.index.symm i
           (p.1,rotate 1 p.2)
  same := by decide

def main : IO Unit := do
  for k in List.range 3 do
    for mask in List.range (2^(2^k)) do
      IO.println s!"test {k} {mask}"
      clauses (Constraint.formula (truthTable k mask))
  IO.println "split"
  clauses triangles.splitFormula
  for mask in List.range 64 do
    let y : Assignment 6 := fun i => if mask.testBit i.val then 1 else 0
    let x := Edges.round repeated y
    IO.println s!"round {mask} {(x 0).val} {(x 1).val}"
