import CubicHP.CircuitTransfer

/-! Three rows with repeated addresses, an unused variable, a padding
    vertex and a two-port permutation which also changes the arrival port. -/
open CubicHP CubicHP.Normalize CubicHP.Amplify

private def P : Problem where
  rows := 3
  vars := 3
  pos := by decide
  data := {
    address := ![![0,0,1],![1,0,1],![1,1,0]]
    accepts i t := if i = 0 then decide (t 0 = t 1)
      else if i = 1 then decide (t 0 ≠ t 1) else decide (t 1 = t 2) }

private def f (k : ℕ) := Equiv.prodCongr (finRotate k) (finRotate 2)
private def D := forward P (n := 4) (by decide) (fun k => f k) (fun k => (f k).injective)
private def S := mixed D.undirected (fun i : Fin 4 => Equiv.addRight i)
private def label (m : ℕ) : Triple := fun k => if m.testBit k.val then 1 else 0
private def test (y : ℕ) (v : Fin 4) := label (y >>> (3*v.val))

def main : IO Unit := do
  for v in List.finRange 4 do
    for i in List.finRange 3 do
      for a in List.finRange 2 do
        for b in [false,true] do
          let e := (v,b,i,a)
          let (w,c,j,d) := D.undirected.graph.turn e
          let mut table := ""
          for u in [:8] do
            for z in [:8] do
              let bit := D.undirected.rel e (label u,label z)
              table := table ++ (if bit = 1 then "1" else "0")
          IO.println s!"P {v.val} {b} {i.val} {a.val} {w.val} {c} {j.val} {d.val} {table}"
  for v in List.finRange 4 do
    for i in List.finRange 4 do
      for j in List.finRange 4 do
        let z := S.graph.turn (v,false,(true,0,1),i,j)
        IO.println s!"M {v.val} {i.val} {j.val} {z.1.val} {z.2.2.2.1.val} {z.2.2.2.2.val}"
  for k in [:512] do
    let x : Clause.Assignment 3 := back P (n := 4) (by decide) (test k)
    IO.println s!"R {k} {(x 0).val} {(x 1).val} {(x 2).val} {P.errors x}"
