import CubicHP.TrackRibbonRoutes

/-! Return the actual expanded path and contact witnesses. -/
open CubicHP.Ratio Elastic Slide.Ribbon

def sample (k : ℕ) (l : Trace) (pairs : List Weave.Edge) : String :=
  let edges := pairs.flatMap fun (x,y) => [tick l x,tick l y]
  let out := (List.range (Elastic.width l + 1)).flatMap fun i =>
    let (x,y,z) := Slide.Ribbon.paint k l i
    [x,y,z]
  String.intercalate " " (edges.map toString) ++ "|" ++ String.intercalate " " (out.map toString)

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [tag,a,b,c] := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "expected tag and three heights")
    let out := match tag with
      | 92 => sample 2 (row92 a) pairs92
      | 94 => sample 2 (row94 a b) pairs94
      | 95 => sample 2 (row95 a b) pairs95
      | 96 => sample 2 (row96 a b) pairs96
      | 97 => sample 2 (row97 a b) pairs97
      | 152 => sample 3 (row152 a b) pairs152
      | 154 => sample 3 (row154 a b c) pairs154
      | _ => "unknown"
    IO.println out
