import CubicHP.TrackHigherTime

/-! Evaluate all positions of the six ground-hook rules. -/
open CubicHP.Ratio.Slide

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [k,u,t,d,n] := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "expected selector and four times")
    let out := (List.range (n+1)).flatMap fun i =>
      let (x,y,z) := if k == 0 then Board.hookPath u t d n i else Board.higher t u d n i
      [x,y,z]
    IO.println (String.intercalate " " (out.map toString))
