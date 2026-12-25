import CubicHP.RowTrace

/-! One line per test, with table flags followed by physical letters.
Return a sequence of (width,rule,price) triples. -/
open CubicHP.Ratio.Frontier.Interval.Opt

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let l::h::xs := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "missing flags")
    let ds := plan (l == 1) (h == 1) xs
    IO.println (String.intercalate " " (ds.flatMap fun d =>
      [toString d.width,toString d.pick.tag,toString d.pick.fee]))
