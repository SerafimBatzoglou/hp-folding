import CubicHP

/-! Executable fixtures for graph assembly and restriction. The
    deliberately small coding parameter tests indexing only. -/
open CubicHP CubicHP.Threshold

private def sizes (i : Fin 3) := i.val+1
private def graph (i : Fin 3) : Graph (sizes i) where
  ab e := (e.val,0)
  bc e := (0,e.val)
  ac e := (e.val,e.val)
  ab_inj := fun _ _ h => Fin.ext (congrArg Prod.fst h)
  bc_inj := fun _ _ h => Fin.ext (congrArg Prod.snd h)
  ac_inj := fun _ _ h => Fin.ext (congrArg Prod.fst h)

private def emit (r : ℕ) : IO Unit := do
  let B := combine r graph
  let G := B.union
  let mut p : Finset (EdgeTriple (total r sizes)) := ∅
  for e in List.finRange (total r sizes) do
    let a := G.ab e
    let b := G.bc e
    let c := G.ac e
    IO.println s!"edge {e.val} {a.1} {a.2} {b.1} {b.2} {c.1} {c.2}"
    if e.val % 5 != 1 then p := insert (e,e,e) p
  for i in List.finRange 3 do
    for j in List.finRange (count r sizes i) do
      let localPack := unpack r graph p i j
      IO.println s!"copy {i.val} {j.val} {localPack.card}"
      for a in List.finRange (sizes i) do
        for b in List.finRange (sizes i) do
          for c in List.finRange (sizes i) do
            if (a,b,c) ∈ localPack then
              IO.println s!"triangle {a.val} {b.val} {c.val}"

def main : IO Unit := emit 1
