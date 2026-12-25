import FccHP.ProbeCostReadback

open FccHP FccHP.Threshold

def task (m : Mode) : Problem ℕ where
  mode := m
  valid x := decide (x % 5 ≠ 4)
  value x := x/3
  initial := 7
  ok := by decide

def report (i : ℕ) : IO Unit := do
  let vals : List (Option ℕ) := (List.range 6).map fun j =>
    if (i+j)%7 = 0 then none else some ((13*i + j*j + 3*j) % 36)
  let run := fun m => vals.foldl (task m).select 7
  IO.println s!"S {i} {run .minimize} {run .maximize}"

def main : IO Unit := do
  for i in [0:252] do report i
  for n in [0:8] do
    for i in [0:40] do
      let a := i*291919
      let b := i*141+17
      let x := fun j => a.testBit j
      let y := fun j => b.testBit j
      IO.println s!"D {n} {a} {b} {RecoverCost.carry x y n}"
  let u := [true,false,true]
  let w := Format.word u
  for i in [0:256] do
    let f : Protect.Bits (StepCode.size w) := fun j => i.testBit j.val
    let a := List.ofFn f
    let result := fun x => (Machine.resultCode (Format.check u x)).length
    IO.println s!"V {i} {result a} {result (a.drop 1)} {result (false :: a)}"
    for j in [0:5] do
      let c := Scan.site (Scan.counts a 0 j)
      let p := if j < w.length then c else 0
      IO.println s!"P {i} {j} {p.1} {p.2.1} {p.2.2}"
