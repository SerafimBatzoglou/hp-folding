import CubicHP.TrackAdjacentTime

/-! Evaluate the two common three-marker turns with an optional dummy. -/
open CubicHP.Ratio.Slide

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [k,t,u,c,d,n] := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "expected kind, t, u, c, d, total duration")
    let ts := #[0,d,d+2,n]
    let s : Board := ⟨if d+2 = n then 2 else 3,fun i => ts[i]!,fun _ => False,fun _ => 0⟩
    let f := if k = 0 then Board.exchange u t c d else Board.adjacent t u c d
    let out := (List.range (s.duration+1)).flatMap fun j =>
      let (x,y,z) := s.finish f false j
      [x,y,z]
    IO.println (String.intercalate " " (out.map toString))
