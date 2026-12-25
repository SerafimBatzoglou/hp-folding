import FccHP.FieldTableInternal

/-! Exact unary tapes at the first three levels. Read both arrays entry
by entry at the fourth, avoiding a large linked list of unary fields. -/
open FccHP FieldTable

def checkLevel (k : ℕ) : IO Unit := do
  let L := Tower.ground k
  if k ≤ 2 then
    let s := String.ofList ((data L).map fun b => if b then '1' else '0')
    IO.println s!"tape {k} {s}"
  for b in [false,true] do
    for i in List.finRange (size k) do
      let row := (List.finRange (size k)).map fun j =>
        toString (cell L b (finProdFinEquiv (i,j))).val
      IO.println s!"row {k} {b.toNat} {i.val} {String.intercalate "," row}"

def main : IO Unit := do
  for k in [0:4] do
    checkLevel k
