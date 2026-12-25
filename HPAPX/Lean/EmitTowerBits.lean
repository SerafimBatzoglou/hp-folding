import CubicHP.StackTowerIterates

/-! Actual binary algorithms and the complete record layers for selected product trees. -/
open CubicHP.Machine CubicHP.Machine.Stack BinaryTower

private def input (d a : ℕ) : Tape :=
  List.ofFn fun i : Fin (2^d) => a.testBit i.val

private def text (s : Tape) : String := String.ofList (s.map fun b => if b then '1' else '0')

private def emit (d a b : ℕ) : IO Unit := do
  let v := input d a
  let w := input d b
  IO.println s!"P {d} {a} {b} {text (times d v w)}"

private def roundsAt (d a : ℕ) : IO Unit := do
  let v := input d a
  for i in [0,1,3,7] do
    IO.println s!"R {d} {a} {i} {text (rounds squareBits d v i)} {text (rounds unshift d v i)}"

private def tree (d a b : ℕ) : IO Unit := do
  let w : Operands := ⟨d,input d a,input d b,List.length_ofFn,List.length_ofFn⟩
  for i in [:d+1] do
    let row := Quad.layer productJobs w i
    IO.println s!"T {d} {a} {b} {i} {text (tableBits row)}"

def main : IO Unit := do
  for d in [:4] do
    for a in [:2^(2^d)] do
      roundsAt d a
      for b in [:2^(2^d)] do
        emit d a b
  for d in [4,5,6] do
    let n := 2^(2^d)
    for a in [0,1,n/2,n-1,n/3,n/7,12345] do
      roundsAt d a
      for b in [1,n-1,n/5,54321] do
        emit d a b
  for d in [:7] do
    let n := 2^(2^d)
    tree d (n/3+1) (n/7+1)
    tree d (n-1) (n/2)
