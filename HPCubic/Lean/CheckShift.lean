import CubicHP.ShiftCost

/-! Execute the actual repair functions on pairs of clipped tag lists. -/
open CubicHP.Ratio.Arm

def decodeTag (code : ℕ) : Tag := match code with
  | 0 => .quiet false
  | 1 => .single 8
  | 2 => .double 18 false
  | _ => .double 18 true

def viewTags (xs ys : Tags) : List ℕ :=
  (List.range xs.length).map fun i =>
    let t := Shift.keep xs.length xs ys i
    if t.two then (if Shift.Move xs.length xs ys i then 3 else 2)
    else if t.active then 1 else 0

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some data := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid tag list")
    let n := data.length / 2
    let xs := (data.take n).map decodeTag
    let ys := (data.drop n).map decodeTag
    IO.println (String.intercalate " " ((viewTags xs ys ++ viewTags ys xs).map toString))
