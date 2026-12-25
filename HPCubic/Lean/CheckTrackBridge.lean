import CubicHP.TrackBridgeTime

/-! Evaluate all positions of the two bridge rules. -/
open CubicHP.Ratio.Slide

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [k,t,u,d] := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "expected four times")
    let out := (List.range (d+3)).flatMap fun i =>
      let (x,y,z) := Board.bridgePath (k == 107) t u d i
      [x,y,z]
    IO.println (String.intercalate " " (out.map toString))
