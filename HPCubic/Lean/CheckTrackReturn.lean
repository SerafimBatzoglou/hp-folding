import CubicHP.TrackReturnTime

/-! Evaluate all positions of the four return rules. -/
open CubicHP.Ratio.Slide

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [u,d,n] := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "expected three times")
    let out := (List.range (n+1)).flatMap fun i =>
      let (x,y,z) := Board.returning u d n i
      [x,y,z]
    IO.println (String.intercalate " " (out.map toString))
