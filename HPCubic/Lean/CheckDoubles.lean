import CubicHP.TipMachine

/-! Compute the entire double, without supplying any intermediate points. -/
open CubicHP.Ratio.Double

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (dir :: moved :: d :: h :: raw) :=
      (line.trimAscii.toString.splitOn " ").mapM String.toInt?
      | throw (IO.userError "invalid input")
    let times := raw.toArray
    let n := h.toNat
    let a := fun i => (times[i]?.getD 0).toNat
    let b := fun i => (times[n+2+i]?.getD 0).toNat
    let body : Draw := fun h u v => strip h u v
      (Tip.actual Tip.solve false h u v) (Tip.actual Tip.solve true h u v)
    let f := wrap body (dir == 1) (moved == 1) d.toNat n a b
    let coords := (List.range (d.toNat+1)).flatMap fun j =>
      let p := f j
      [p.1,p.2.1,p.2.2]
    IO.println (String.intercalate " " (coords.map toString))
