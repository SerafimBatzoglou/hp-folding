import CubicHP.BranchData

/-! Export only primary ordinals and credits, deliberately erasing
the actions. The regression recovers witnesses from physical times. -/
open CubicHP.Ratio.LocalPlan CubicHP.Ratio.Arm

def readRow (xs : List Int) : Row :=
  ⟨cap 228 xs.length,fun j => cap 378 (((xs.take j.val).map Int.natAbs).sum),
    fun j => decide (xs[j.val]?.getD 0 < 0)⟩

def dump (xs : Tags) (ds : List ℕ) : String :=
  let fields := (List.range xs.length).flatMap fun i =>
    let x := CubicHP.Ratio.Arm.read xs i
    [ordinal ds i,ordinal ds (i+1),x.credit,x.fee]
  String.intercalate " " (fields.map toString)

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (phase :: xs) := (line.trimAscii.toString.splitOn " ").mapM String.toInt?
      | throw (IO.userError "invalid row")
    let r := readRow xs
    let selected := optimize r 0 phase.toNat r.len
    IO.println (dump (tags r 0 selected) (widths selected))
