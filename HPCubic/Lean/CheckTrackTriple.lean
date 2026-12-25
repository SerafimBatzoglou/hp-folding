import CubicHP

/-! Compute all positions on the last nine rules. -/
open CubicHP.Ratio Slide.Ribbon

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [k,a,b,u,v,c,d,n] := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "expected rule and seven times")
    let path := match k with
      | 7 => lineAcross a u c d n
      | 8 => lineSpaced a b u v c d n
      | 118 | 119 => lineTwice c d n
      | 134 | 135 => lineShort c d n
      | 138 | 139 => lineTrio a u b v c d n
      | 143 => lineRich a u c d n
      | _ => fun _ => (0,0,0)
    let out := (List.range (n+1)).flatMap fun i =>
      let (x,y,z) := path i
      [x,y,z]
    IO.println (String.intercalate " " (out.map toString))
