import FccHP.RotationEquality

/-! Small executable probes for offsets, occurrence order, padding and the two returned ports. -/
open FccHP
open FccHP.Format (unaries Data)

def graph : Data :=
  [1,3,1,2,2].flatMap unaries ++ (List.range 256).map (fun i => decide (i%7 < 3)) ++
    unaries 1 ++ (List.range 16).map (fun i => decide (i%5 = 0))

def small : Expander.Seed 2 :=
  (Equiv.addRight 23).prodCongr (Equiv.addRight 1)

def old : Rotation.Map 1 16 := (Equiv.refl _).prodCongr (Equiv.addRight 3)

def main : IO Unit := do
  for j in [0,1,2,3,4] do
    IO.println s!"field {j} {Access.get graph j}"
  for j in [0,3,254,255] do
    IO.println s!"test {j} {Access.test graph 0 j}"
  for j in [0,1,14,15] do
    IO.println s!"read {j} {Access.observe graph 0 j}"
  IO.println s!"address {Access.input graph 0}"
  let a := [0,4,4,2,1,1,3,2,1,2,1].flatMap unaries
  for j in [0:8] do
    let v := Occurrence.owner a j
    let k := Occurrence.rank a j
    IO.println s!"copy {j} {v} {k} {Occurrence.groups a j} {Occurrence.select a v k}"
  for i in [0,1,62,103,255] do
    for d in [0,3,10,15] do
      let r := Rotation.grow small (Rotation.table 1 old) i d
      IO.println s!"grow {i} {d} {r.1} {r.2}"
  for m in [1:9] do
    for n in [1:m+1] do
      for x in [0:n] do
        for d in [0:3*((m+n-1)/n+1)] do
          let r := Rotation.pad 3 n m (fun i j => ((i+2*j+1)%m,(j+1)%3)) (x,d)
          IO.println s!"pad {n} {m} {x} {d} {r.1} {r.2}"
