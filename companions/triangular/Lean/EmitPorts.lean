import CubicHP.StackMixedPorts

/-! Small full tables and samples of the actual fixed permutation on occurrences. -/
open CubicHP CubicHP.Amplify CubicHP.Machine.Stack CubicHP.Mix

private def small (a : Fin 2) : Equiv.Perm (Fin 16) :=
  if a = 0 then finRotate 16 else Equiv.swap 0 7

private def digits4 : Fin 16 ≃ ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
  (@finProdFinEquiv 4 4).symm.trans (Equiv.prodCongr (@finProdFinEquiv 2 2).symm (@finProdFinEquiv 2 2).symm)

private def P : Problem where
  rows := 7
  vars := 6
  pos := by decide
  data := {
    address i j := ⟨(i.val*i.val+3*j.val*j.val+j.val+1)%5,by omega⟩
    accepts i w := decide ((i.val+(w 0).val+2*(w 1).val+3*(w 2).val)%3 = 1) }

private def tripleAt (m : ℕ) : Triple := fun i => if m.testBit i.val then 1 else 0

private def run (i : Fin (Normalize.width degree P)) (j : Fin 3) (z : ℕ) : IO Unit := do
  let a : Fin (degree*degree) := ⟨z % (degree*degree),Nat.mod_lt _ (by decide +kernel)⟩
  let b := (true,(true,j,a),(0 : Fin degree),(1 : Fin degree))
  let s := Normalize.normal graphs (by decide +kernel) P
  let (v,flag,(dir,k,c),u,w) := s.graph.turn (i,b)
  let mut table := ""
  for x in [:8] do
    for y in [:8] do
      let t := s.rel (i,b) (tripleAt x,tripleAt y)
      table := table ++ (if t == 1 then "1" else "0")
  IO.println s!"M {i.val} {j.val} {z} {v.val} {flag} {dir} {k.val} {c.val} {u.val} {w.val} {table}"

def main : IO Unit := do
  for j in [:3] do
    let g := tower small (Equiv.refl (Fin 16)) digits4 j
    for t in Expander.rows (Numbering.fin 16) g do
      IO.println s!"S {j} {t.length}"
  let d := degree
  for i in List.finRange P.rows do
    for j in List.finRange 3 do
      let e := (i,j)
      let v := (Normalize.layout P).var e
      let r := Positions.rank (Normalize.layout P) v e
      IO.println s!"R {i.val} {j.val} {v.val} {r} {(Positions.place P e).val}"
  for i in [0,1,2,3,4,5,6,7,d-1] do
    if h : i < Normalize.width degree P then
      for j in List.finRange 3 do
        for k in [0,1,257,1303595175207124,d-1,d,d+257,2*d-1,d*d-1] do
          run ⟨i,h⟩ j k
  for j in [0,1,2,3] do
    let n := d^j
    for i in [0,n/2,n-1] do
      for c in [0,1,257,d-1,712364725631234] do
        if h : i < degree^j then
          let t : Fin degree := ⟨c%degree,Nat.mod_lt _ (by decide +kernel)⟩
          let m := graphs j t
          IO.println s!"I {n} {i} {c} {(m ⟨i,h⟩).val} {(m.symm ⟨i,h⟩).val}"
