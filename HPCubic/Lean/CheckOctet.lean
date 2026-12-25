import CubicHP.OctetBranch

/-! Replay the four choices on arbitrary relative times from each group. -/
open CubicHP.Ratio.Octet

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (a :: b :: c :: data) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid input")
    if data.length != a+b+c+4 then throw (IO.userError "invalid sample sizes")
    let t := fun j k =>
      let idx := [0,a+1,a+b+2,a+b+c+3][j]?.getD 0
      data[idx+k]?.getD 0
    let f := path a c t
    let coords := (List.range (t 3 0+1)).flatMap fun j =>
      let p := f j
      [p.1,p.2.1,p.2.2]
    IO.println (String.intercalate " " (coords.map toString))
