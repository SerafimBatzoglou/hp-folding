import CubicHP.TrackFamilies

/-! Inspect the verified routes using a local clock supplied by the replay. -/
open CubicHP CubicHP.Ratio CubicHP.Ratio.Slide

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let route::xs := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "missing route")
    let ts := xs.toArray
    let s : Board := ⟨ts.size-1,fun i => ts[i]!,fun _ => False,fun _ => 0⟩
    let path := if route == 1 then s.reversePlain else
      if route == 120 then Weave.ladder s.duration else s.plain
    let out := (List.range (s.duration+1)).flatMap fun j =>
      let (x,y,z) := path j
      [x,y,z]
    IO.println (String.intercalate " " (out.map toString))
