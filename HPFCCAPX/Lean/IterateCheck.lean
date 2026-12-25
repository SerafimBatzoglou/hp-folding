import FccHP.IterateFamily

/-! Evaluate the numbering in each direction on small dependent alphabets. -/
open FccHP FccHP.Iterate FccHP.Power

def tests (t : ℕ) : IO Unit := do
  let a := (Number.fin 2).report (Number.fin 2) t
  for k in List.finRange a.size do
    let u := a.id.symm k
    let mut row := ""
    for j in List.finRange t do
      for p in List.finRange (2^j.val) do
        let path : Fin j.val → Fin 2 := fun i => if p.val.testBit i.val then 1 else 0
        row := row ++ toString (u j path).val
    IO.println s!"{t} {k.val} {(a.id u).val} {row}"

def main : IO Unit := do
  for t in [1,2,3] do tests t
  for t in [1,2,3,17,32,1000] do
    for m in [1:260] do
      let k := Nat.clog 2 m
      let a := iterRate t (1/m) k
      IO.println s!"a {t} {m} {k} {a.num} {a.den}"
