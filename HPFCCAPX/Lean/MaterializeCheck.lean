import FccHP.MaterializeTable

/-! Exercise full materialization, including all 256 combinations on each edge. -/
open FccHP Iterate

def sample : System 3 where
  vars := 4
  tests := 5
  src := {
    graph := {
      left i := Fin.ofNat 4 (i.val+1)
      right i := Fin.ofNat 4 (3*i.val)
      test i v := v.1 (Fin.ofNat 4 i.val) + v.2 (Fin.ofNat 4 (i.val+2)) }
    atInput j := Fin.ofNat 4 (2*j.val+1)
    read j a := 1+a (Fin.ofNat 4 (j.val+1)) }

def main : IO Unit := do
  let cache := Materialize.store sample
  let B := Materialize.load cache
  IO.println s!"N {B.vars} {B.tests} {Materialize.entries cache}"
  for i in List.finRange B.tests do
    let G := B.src.graph
    for k in List.finRange 256 do
      let x := Materialize.pairs.id.symm k
      IO.println s!"T {i.val} {(G.left i).val} {(G.right i).val} {k.val} {(G.test i x).val}"
  for j in List.finRange 3 do
    for k in List.finRange 16 do
      let a := Number.symbol.id.symm k
      IO.println s!"D {j.val} {(B.src.atInput j).val} {k.val} {(B.src.read j a).val}"
