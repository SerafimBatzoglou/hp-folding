import CubicHP.TrackBoxTime

/-! Evaluate all positions of the stretched tag 123 drawing. -/
open CubicHP.Ratio.Slide

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let u := line.trimAscii.toString.toNat!
    let out := (List.range (u+9)).flatMap fun j =>
      let (x,y,z) := Board.boxPath u j
      [x,y,z]
    IO.println (String.intercalate " " (out.map toString))
