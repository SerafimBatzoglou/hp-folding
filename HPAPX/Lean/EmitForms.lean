import CubicHP.StackTowerSymbolProgram

/-! Run the binary form and power recursions without calling the abstract field API. -/
open CubicHP.Machine CubicHP.Machine.Stack BinaryTower

private def input (d a : ℕ) : Tape :=
  List.ofFn fun i : Fin (2^d) => a.testBit i.val

private def text (s : Tape) : String := String.ofList (s.map fun b => if b then '1' else '0')

private def symbols (i j k limit : ℕ) : IO Unit := do
  let t := 2^i
  let n := 2^j
  for mask in [:2^n] do
    let v := ((input j mask).map fun b => input i (if b then 1 else 0)).flatten
    for p in [:min limit (2^t)] do
      let r := input i p
      let blocks := (List.range k).map fun m =>
        form i j (rounds squareBits (i+j) v m) r (input i 1)
      let out := r ++ blocks.flatten ++ List.replicate 3 false
      IO.println s!"code {t} {n} {k} {mask} {p} {text out}"

private def rows (i j : ℕ) (coeff args : List ℕ) : IO Unit := do
  for v in coeff do
    for r in args do
      for s in args do
        let b := form i j (input (i+j) v) (input i r) (input i s)
        IO.println s!"form {2^i} {2^j} {v} {r} {s} {text b}"

def main : IO Unit := do
  symbols 1 1 2 4
  symbols 2 2 2 16
  symbols 3 2 3 4
  for i in [:3] do
    for j in [:4-i] do
      rows i j (List.range (2^(2^(i+j)))) (List.range (2^(2^i)))
  for i in [1,2,3] do
    let q := 2^(2^i)
    let n := 2^(2^(i+3))
    rows i 3 [0,1,n/2,n/3,n/7,n-1] [0,1,q/2,q-1]
