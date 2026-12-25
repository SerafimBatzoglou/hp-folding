import FccHP.TorusScan

/-! Read AC-indexed pairs of AB and BC indices from standard input.
A line is a list of packed pairs, one slot per center, encoded in base g.
Zero denotes a missing triangle. -/
open FccHP FccHP.Torus

def fixture : Scheme 1 2 := fun _ _ => 0

def decodeFixture (line : String) : Selection (count 1 2) :=
  let xs := (line.splitOn " ").toArray
  let g := count 1 2
  fun k => do
    let s ← xs[k.val]?
    let j ← s.toNat?
    if j = 0 then none else
      let l := (j-1)/g
      let r := (j-1)%g
      if h : l < count 1 2 ∧ r < count 1 2 then some (⟨l,h.1⟩,⟨r,h.2⟩)
      else none

def main : IO Unit := do
  let G := graph fixture
  for k in List.finRange (count 1 2) do
    let a := G.ab k
    let b := G.bc k
    let c := G.ac k
    IO.println s!"{a.1} {a.2} {b.1} {b.2} {c.1} {c.2}"
  let input ← IO.getStdin
  let out ← IO.getStdout
  out.flush
  for s in (← input.readToEnd).splitOn "\n" do
    if s.isEmpty then continue
    let c := decodeFixture s
    let L := recoverScan fixture c
    IO.println s!"{c.size} {decide ((0 : Fin 2) ∈ L)} {decide ((1 : Fin 2) ∈ L)}"
