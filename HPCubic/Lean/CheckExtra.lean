import CubicHP.ExtraBranch

/-! Evaluate the formal extra single and expose the exceptional row index. -/
open CubicHP.Ratio

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (d :: q :: data) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid input")
    if q < 2 || q > 28 || data.length != 2*q+3 then throw (IO.userError "invalid sample sizes")
    let u := fun i => data[i]?.getD 0
    let v := fun i => data[q+i]?.getD 0
    let f := Single.extraPath Elastic.Extra.book q d u v
    let row := Elastic.Extra.index q u v
    let coords := (List.range (d+1)).flatMap fun j =>
      let p := f j
      [p.1,p.2.1,p.2.2]
    IO.println (String.intercalate " " (toString row :: coords.map toString))
