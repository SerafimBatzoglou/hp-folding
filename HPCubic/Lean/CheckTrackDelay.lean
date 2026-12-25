import CubicHP.TrackDelayTime

/-! Evaluate the first and second retained H choices on a delay. -/
open CubicHP CubicHP.Ratio.Slide

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let k::t::xs := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "missing parameters")
    let ts := xs.toArray
    let s : Board := ⟨ts.size-1,fun i => ts[i]!,fun _ => False,fun _ => 0⟩
    let out := (List.range (s.duration+1)).flatMap fun j =>
      let (x,y,z) := s.delay k t j
      [x,y,z]
    IO.println (String.intercalate " " (out.map toString))
