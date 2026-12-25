import FccHP.PolyCostForward

open FccHP

def showBits (a : List Bool) : String :=
  String.ofList (a.map (fun b => if b then '1' else '0'))

def probe (n : ℕ) : IO Unit := do
  let L := Tower.ground n
  let seq := fun m z => (List.range m).map fun j => L.number (Fin.ofNat _ ((z+3*j)*(z+j+2)))
  for i in [0:7] do
    for j in [0:7] do
      let a := seq i j
      let b := seq j (7*i + 3)
      let out := fun v => showBits (PolyCost.data L v)
      IO.println s!"T {n} {i} {j} {out (Tape.sum a b)} {out (Tape.product a b)}"
  for k in [0:4] do
    let m := Tape.modulus L.mark k
    for i in [0:12] do
      let a : Seven.Bits (2^k) := fun j => (i*317).testBit j.val
      let z := Fin.ofNat (2^(2^n)) (i*11+7)
      let t := Tape.calcTuple m 5 L.number (a,z)
      let p := List.ofFn (Coding.fieldBits (w := 6*2^n+3) L.number t)
      IO.println s!"B {n} {k} {i} {showBits p}"

def main : IO Unit := do
  for n in [0:4] do probe n
