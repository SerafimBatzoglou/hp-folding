import CubicHP.TrackNotchTime

/-! Evaluate all positions of the two notch orientations. -/
open CubicHP.Ratio.Slide

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [u,c,d] := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "expected three times")
    let out := (List.range (d+3)).flatMap fun i =>
      let (x,y,z) := Board.notch u c d i
      [x,y,z]
    IO.println (String.intercalate " " (out.map toString))
