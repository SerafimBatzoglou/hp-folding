import CubicHP.CoupledBranch

/-! Exercise the canonical drawing on measured spacings. A nonzero
bend time requests the artificial first level of a coupled single. -/
open CubicHP.Ratio.Single

def getTime (times : List Nat) (j : Nat) := times[j]?.getD 0

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (d :: x :: h :: times) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid input")
    let u := getTime (times.take h)
    let v := getTime (times.drop h)
    let path := if x = 0 then basic d (h-1) u v else basic d h (insertHead x u) v
    let coords := (List.range (d+1)).flatMap fun j =>
      let p := path j
      [p.1,p.2.1,p.2.2]
    IO.println (String.intercalate " " (coords.map toString))
