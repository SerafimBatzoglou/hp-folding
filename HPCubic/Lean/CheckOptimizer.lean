import CubicHP.Ceilings

/-! Standalone regression driver. The audit and theorem never read test data. -/
open CubicHP.Ratio.LocalPlan

def buildRow (xs : List Int) : Row :=
  ⟨cap 228 xs.length,fun j => cap 378 (((xs.take j.val).map Int.natAbs).sum),
    fun j => decide (xs[j.val]?.getD 0 < 0)⟩

def main (args : List String) : IO Unit := do
  if args == ["ceilings"] then
    for j in [1:106] do IO.println (ceiling j)
    return
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (phase :: xs) := ((line.trimAscii.toString.splitOn " ").mapM String.toInt?)
      | throw (IO.userError "invalid row")
    let r := buildRow xs
    let selected := optimize r 0 phase.toNat r.len
    IO.println s!"{emitted selected} {value r 0 selected}"
