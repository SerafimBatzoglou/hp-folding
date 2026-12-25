import CubicHP.StackAccessors

/-! Compare padded scores and emit the real indexed entries, including invalid/empty ones. -/
open CubicHP CubicHP.Machine CubicHP.Machine.Stack CubicHP.BinarySource

private def mark (s : Tape) : String :=
  "b" ++ String.join (s.map fun b => if b then "1" else "0")

private def exampleTask (mode : Bool) : Threshold.Instance Candidate where
  feasible x := (binary x).head?.getD false
  value x := Wires.value (binary x).tail
  maximize := mode
  seed := [true,true,false].map finTwoEquiv.symm

private def small := (List.range 7).flatMap fun n =>
  (List.range (2^n)).map fun i => (List.range n).map fun j => i.testBit j

private def casesAt : List Tape :=
  [[],[false,true,true],[true],[true,true],[true,true,false,false],[true,false,true]]

def main : IO Unit := do
  for x in small do
    let results := String.join (small.map fun y =>
      if partialCmp x y (x.length + y.length) then "1" else "0")
    let w := (List.range (x.length+2)).map (fun i => mark (bitAt x i))
    IO.println s!"W {mark x} {results} {String.intercalate " " w}"
  for n in [:5] do
    for j in [:6^n] do
      let xs := (List.range n).map fun i =>
        (casesAt[(j/6^i)%6]!).map finTwoEquiv.symm
      let out := fun m => mark (binary ((exampleTask m).select xs))
      let w := (List.range (n+2)).map fun i => mark (entry xs i)
      IO.println s!"S {n} {j} {out false} {out true} {String.intercalate " " w}"
