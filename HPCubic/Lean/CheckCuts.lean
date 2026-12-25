import CubicHP.CutScore

/-! Report both cardinalities and doubled signed credits for every cut. -/
open CubicHP.Ratio.Slide

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some xs := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid input")
    let a := xs.toArray
    let n := a.size / 3
    let color := fun i => a[3*i]?.getD 0 == 1
    let d := fun i => a[3*i+1]?.getD 0
    let b := fun i => a[3*i+2]?.getD 0
    let q := (row n color true).card
    let raw := (List.range n).flatMap fun j =>
      [toString (selected n q j color false).card, toString (selected n q j color true).card,
        toString (2*credit n q j color (point d b))]
    IO.println (String.intercalate " " raw)
