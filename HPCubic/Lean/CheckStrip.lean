import CubicHP.StripTime

/-! Only the two short turns and clocks are supplied to Lean. -/
open CubicHP.Ratio.Double

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (height :: size :: raw) := (line.trimAscii.toString.splitOn " ").mapM String.toInt?
      | throw (IO.userError "invalid input")
    let data := raw.toArray
    let h := height.toNat
    let u := fun i => (data[i]?.getD 0).toNat
    let v := fun i => (data[h+1+i]?.getD 0).toNat
    let tip := fun s t i =>
      let k := 2*h+4 + 3*(s+(i-t))
      (data[k]?.getD 0,data[k+1]?.getD 0,data[k+2]?.getD 0)
    let f := strip h u v (tip 0 (u (last h false))) (tip size.toNat (v (last h true)))
    let coords := (List.range (v (h+2)+1-u 0)).flatMap fun j =>
      let p := f (u 0+j)
      [p.1,p.2.1,p.2.2]
    let pairs := (List.range (3*h-2)).flatMap fun j =>
      let e := times u v (entry h j)
      [Int.ofNat e.1,Int.ofNat e.2]
    IO.println (String.intercalate " " ((coords ++ pairs).map toString))
