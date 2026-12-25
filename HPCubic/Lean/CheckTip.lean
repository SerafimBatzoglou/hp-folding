import CubicHP.TipBranch

/-! Return the actual tipped path, including the new late-start case. -/
open CubicHP.Ratio.Single

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (d :: h :: times) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid input")
    if h == 0 || times.length != 2*h+2 then throw (IO.userError "invalid sample sizes")
    let u := times.take h
    let v := times.drop h
    let path := tipped d (h-1) (fun i => u[i]?.getD 0) (fun i => v[i]?.getD 0)
    let coords := (List.range (d+1)).flatMap fun j =>
      let p := path j
      [p.1,p.2.1,p.2.2]
    IO.println (String.intercalate " " (coords.map toString))
