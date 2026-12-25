import FccHP.TorusDegree

/-! Emit actual numerical edge arrays for three gluing patterns. -/
open FccHP FccHP.Torus

def allEight (i : Fin 8) (d : Side) : Fin 2 :=
  ⟨(i.val / 2^d.val)%2,by omega⟩

def cyclic (i : Fin 25) (d : Side) : Fin 5 :=
  ⟨(i.val/5+d.val*(i.val%5))%5,by omega⟩

def emitGraph {n m : ℕ} (M : Scheme n m) : IO Unit := do
  let G := graph M
  for k in List.finRange (count n m) do
    let a := G.ab k
    let b := G.bc k
    let c := G.ac k
    IO.println s!"{a.1} {a.2} {b.1} {b.2} {c.1} {c.2}"

def main : IO Unit := do
  emitGraph (fun (_ : Fin 6) (_ : Side) => (0 : Fin 1))
  emitGraph allEight
  emitGraph cyclic
