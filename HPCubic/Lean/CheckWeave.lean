import CubicHP.WeaveScore

/-! Run the same position functions as the assembly proof. -/
open CubicHP CubicHP.Ratio.Weave

def ordinaryRail (b : Bool) (marks : List ℕ) : Rail where
  mark i := marks[i]?.getD 0
  draw i := ordinary marks.length b i (marks[i+1]?.getD 0 - marks[i]?.getD 0)

def showPath (c : Belt) (a pad : ℕ) : String :=
  let w := List.replicate (c.length-pad) Letter.H
  let ts := List.range (c.length+1) ++ (List.range w.length).map (tick w a)
  String.intercalate " " (ts.flatMap fun i =>
    let p := c.path i
    [toString (X p),toString (Y p),toString (Z p)])

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (n :: high :: low :: a :: pad :: t) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid weave input")
    IO.println (showPath ⟨n,ordinaryRail false (t.take n),ordinaryRail true (t.drop n),
      high,low⟩ a pad)
