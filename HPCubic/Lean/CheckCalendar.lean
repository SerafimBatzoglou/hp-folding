import CubicHP.CalendarDone

/-! Run the exact optimizer, slot generator and prefix-width batches
on supplied interval rows. Supply center times explicitly for replay. -/
open CubicHP.Ratio.Frontier.Interval.Opt CubicHP.Ratio.Frontier.Interval.Edit

def rowData (p : Bool) (data : List ℕ) : IO (List (ℕ × Event) × List ℕ) := do
  let l::h::rev::n::xs := data | throw (IO.userError "missing row")
  let s := xs.take n
  let ts := ((xs.drop n).take (n+1)).toArray
  let ds := plan (l == 1) (h == 1) s
  let normal := generate (issue s ds) 0 0
  let scanned := (List.range ds.length).flatMap (batch s ds 0 0) ++
    [⟨prefixWidth ds ds.length,ds.length,false,0⟩]
  unless normal == scanned do throw (IO.userError "traceback mismatch")
  let events := normal.map fun z =>
    let d := ts[z.rank]! + 2*z.cost
    (p.toNat + (if rev == 1 then ts[n]!-d else d), p, z)
  return (if rev == 1 then events.reverse else events, xs.drop (2*n+1))

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let data := (line.trimAscii.toString.splitOn " ").map String.toNat!
    let (a,ys) ← rowData false data
    let (b,zs) ← rowData true ys
    unless zs.isEmpty do throw (IO.userError "trailing input")
    let merged := a.merge b (fun x y => decide (x.1 ≤ y.1))
    let keyOf := fun x : ℕ × Event => 2*x.1+x.2.1.toNat
    let rankOf := fun x => ((a++b).filter (fun y => decide (keyOf y < keyOf x))).length
    let nums := merged.flatMap fun x =>
      let v := x.2.2
      [rankOf x,x.1,x.2.1.toNat,v.rank,v.owner,v.cost,v.bonus]
    IO.println (String.intercalate " " (nums.map toString))
