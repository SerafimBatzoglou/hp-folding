import FccHP.RepeatCostSource

/-! Test occurrence ordering and the six repeated endpoint columns at tiny
scales, including empty levels, shared local numbers and exact division. -/
open FccHP Tripartite Graded

def testRows (n : ℕ) (k : Fin 4) : Clause.Formula 7 n where
  name x := Fin.ofNat 7 ((k.val*(x.1.val+3)*x.2.val + k.val*x.1.val)/2)
  sign x := x.2 == 1

def levelSize (k : ℕ) (i : Fin 4) := (i.val*3+k)%5
def names (k : ℕ) (i : Fin 4) := (2*i.val+k)%4+1

def testGraph (k : ℕ) (i : Fin 4) : Tripartite (Fin (names k i)) (levelSize k i) :=
  let tab := fun (d : ℕ) (x : Fin (levelSize k i)) =>
    let n := names k i
    have : NeZero n := ⟨by unfold n names; omega⟩
    (Fin.ofNat n (x.val+2*d+i.val),Fin.ofNat n (3*x.val+d+k))
  ⟨tab 0,tab 1,tab 2⟩

def main : IO Unit := do
  for n in [1,2,4,10,19] do
    for k in List.finRange 4 do
      let F := testRows n k
      for j in List.finRange (n*3) do
        let x := Clause.positions n j
        let z := F.name x
        let t := Occurrence.prior (ClauseCost.owner F) z j.val
        let y := Clause.Split.var (Clause.after F x)
        IO.println s!"occ {n} {k.val} {j.val} {z.val} {t} {y.val} {ClauseCost.select F z t}"
  for r in [0,1] do
    for k in [0:5] do
      let g := levelSize k
      let nv := names k
      let G := repeated r (testGraph k)
      IO.println s!"size {r} {k} {total r g} {population r g nv}"
      for i in List.finRange 4 do
        for j in List.finRange (copies r g i) do
          for v in List.finRange (nv i) do
            let id := (vertexNumber r g nv ⟨⟨i,j⟩,v⟩).val
            IO.println s!"name {r} {k} {i.val} {j.val} {v.val} {id} {RepeatCost.rank (copies r g) nv i j.val v.val}"
          for e in List.finRange (g i) do
            let id := edgeNumber r g ⟨⟨i,j⟩,e⟩
            let a := G.ab id
            let b := G.bc id
            let c := G.ac id
            IO.println s!"edge {r} {k} {i.val} {j.val} {e.val} {id.val} {a.1} {a.2} {b.1} {b.2} {c.1} {c.2}"
