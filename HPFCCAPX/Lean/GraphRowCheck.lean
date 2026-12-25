import FccHP.GraphRowQueries

/-! Export predicate and address calculations at testable scales without constructing the large graph. -/
open FccHP FccHP.GraphRow

def bits (xs : List Bool) := String.ofList (xs.map fun b => if b then '1' else '0')

def main : IO Unit := do
  for i in List.finRange 16 do
    let x := Iterate.Number.symbol.id.symm i
    IO.println s!"symbol {i.val} {bits (List.ofFn (Iterate.flag ∘ x))}"
  for n in [0,1,2,3,5,8,15] do
    for m in [0,1,2,5,7,14,17,35] do
      let a := Format.unaries n ++ Format.unaries (m+2) ++ Format.unaries m ++ [true,false]
      IO.println s!"dims {n} {m} {inputs a} {checks a} {Normalize.count (checks a) (inputs a)}"
  let tests : List (List Bool) :=
    [List.replicate 16 false,List.replicate 16 true] ++
    (List.finRange 16).map (fun j => List.ofFn fun i : Fin 16 => decide (i = j)) ++
    ((List.range 11).map fun k => List.ofFn fun i : Fin 16 => decide ((k*i.val+7)%11 < 5))
  for q in [tests.flatten,[],[true,false],[true,true,true,false]] do
    IO.println s!"table A{bits q} A{bits (expand q)}"
