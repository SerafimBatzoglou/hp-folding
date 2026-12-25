import CubicHP.TrackProgram

/-! Probe exactly which positive-block query is issued at each time.
For other times report real ladder and center coordinates. -/
open CubicHP CubicHP.Ratio.Slide

def request : Board.Plans :=
  fun a b j => (-2*(a:ℤ)-1,b,j)

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let n::xs := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "missing width")
    let v := xs.toArray
    let s : Board := ⟨n,fun i => v[i]!,fun _ => False,fun i => v[n+1+i]!⟩
    let cut := fun i => v[2*n+2+i]! == 1
    let path := s.plot cut (s.fill request)
    let out := (List.range (s.duration+1)).flatMap fun j =>
      let (x,y,z) := path j
      [x,y,z]
    IO.println (String.intercalate " " (out.map toString))
