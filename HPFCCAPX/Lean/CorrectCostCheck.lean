import FccHP.CorrectCostReceive

open FccHP CorrectCost Protect

def showTape (xs : List Bool) := String.ofList (xs.map (fun b => if b then '1' else '0'))

def sampleRows (t m n k : ℕ) : List (Linear.Row (F t) (Fin n)) :=
  List.ofFn fun i : Fin m =>
    let val := fun j => (k + 7*i.val + j*j + (2*i.val + k + 1)*j) % (prime t)
    let coeff := fun j : Fin n =>
      if (k+i.val)%4 = 0 ∨ (k+j.val)%5 = 1 then 0 else (val j.val : F t)
    ⟨coeff,((k*k+3*i.val+i.val*i.val : ℕ) : F t)⟩

def main : IO Unit := do
  for t in [1,2,3,5] do
    for m in [0,1,3,5] do
      for n in [0,1,2,4] do
        for k in [0:6] do
          let rows := sampleRows t m n k
          let idx := Equiv.refl (Fin n)
          for j in [0:m+1] do
            let a := stage idx rows j
            IO.println s!"{t} {m} {n} {k} {j} {showTape (tape idx a)} X{showTape (answer idx a)}"
