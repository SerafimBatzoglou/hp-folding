import CubicHP.SourceTransfer

/-! Check emitted circuits for the selector and the scaled comparisons. -/
open CubicHP CubicHP.Wires

private def input (i : ℕ) : Device (Fin 4) :=
  Device.last (.var ⟨i%4,by omega⟩)

private def truth (d : Device (Fin 4)) : String :=
  let c := d.build id
  String.join ((List.range 16).map fun k =>
    let z : Clause.Assignment 4 := fun i => if k.testBit i.val then 1 else 0
    if c.run z then "1" else "0")

def main : IO Unit := do
  for mode in [false,true] do
    for (u,v) in [(1,1),(5,2),(7,3),(3,7),(121,100)] do
      for seed in [:16] do
        let d := Device.test 0 mode u v seed 4 input
        IO.println s!"C {mode} {u} {v} {seed} {d.cost} {truth d}"
  for table in [:16] do
    let result := fun i : ℕ => Device.constant (0 : Fin 4) (table.testBit i)
    let d := Device.choose input result (result 0) (List.range 4)
    IO.println s!"L {table} {d.cost} {truth d}"
