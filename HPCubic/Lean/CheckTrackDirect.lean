import CubicHP.TrackDirectTime

/-! Evaluate all positions of the eight direct and relaxed rules. -/
open CubicHP.Ratio.Slide

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [u,d,t,n] := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "expected four times")
    let out := (List.range (n+1)).flatMap fun i =>
      let (x,y,z) := Board.directPath u d t n i
      [x,y,z]
    IO.println (String.intercalate " " (out.map toString))
