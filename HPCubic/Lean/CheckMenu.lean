import CubicHP.HookTime

/-! Expose the actual menu order, inverse height formulas, and spatial
reflection to an independent test. No action data or accepted proofs. -/
open CubicHP.Ratio.Single

def reflected : List Int → List Int
  | x :: y :: z :: rest =>
    let p := mirror true (x,y,z)
    p.1 :: p.2.1 :: p.2.2 :: reflected rest
  | _ => []

def main : IO Unit := do
  for s in menu do
    let values := (List.range 63).map fun r =>
      let h := s.height r
      if s.price h = r then h else 0
    IO.println (String.intercalate " " ((reprStr s) :: values.map toString))
  for h in List.range 97 ++ [257] do
    let coords := (List.range (2*h+3)).flatMap fun j =>
      let p := hook h j
      [p.1,p.2.1,p.2.2]
    IO.println (String.intercalate " " (coords.map toString))
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some xs := (line.trimAscii.toString.splitOn " ").mapM String.toInt?
      | throw (IO.userError "invalid site sequence")
    if xs.length % 3 != 0 then throw (IO.userError "incomplete site")
    IO.println (String.intercalate " " ((reflected xs).map toString))
