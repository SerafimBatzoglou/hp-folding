import FccHP.SplitUnbounded

/-! One port query at a time, even at very large vertex counts. -/
open FccHP.Clause.Split

def main : IO Unit := do
  let input ← IO.getStdin
  for s in (← input.readToEnd).splitOn "\n" do
    if s.isEmpty then continue
    let [n,x,d] := (s.splitOn " ").filterMap String.toNat? | throw (IO.userError "bad query")
    if h : x < n ∧ d < degree then
      let G := graphs n
      let e : Fin n × Fin degree := (⟨x,h.1⟩,⟨d,h.2⟩)
      let y := G e
      let z := G.symm e
      IO.println s!"{y.1} {y.2} {z.1} {z.2}"
    else throw (IO.userError "invalid port")
