import CubicHP.TrackDoubleBendTime

/-! Evaluate every position through the common ladder exit. -/
open CubicHP.Ratio Slide Single

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [x,u,c,w,d,n] := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "expected six times")
    let arm := if w == 0 then singleBend u c d else doubleBend x u c w d
    let out := (List.range (n+1)).flatMap fun i =>
      let (x,y,z) := Board.withLadder 1 d n arm i
      [x,y,z]
    IO.println (String.intercalate " " (out.map toString))
