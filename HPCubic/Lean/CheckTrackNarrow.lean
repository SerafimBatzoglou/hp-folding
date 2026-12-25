import CubicHP.TrackNarrowTime

/-! Evaluate the four-contact narrow drawing through its last exit. -/
open CubicHP.Ratio Slide Elastic

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [a,b,u,c,w,d,n] := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "expected seven times")
    let out := (List.range (n+1)).flatMap fun i =>
      let (x,y,z) := Board.withLadder 1 d n (narrowPath a b u c w d) i
      [x,y,z]
    IO.println (String.intercalate " " (out.map toString))
