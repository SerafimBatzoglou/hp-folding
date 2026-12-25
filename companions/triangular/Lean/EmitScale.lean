import CubicHP.StackSeedLimit

/-! Compare the quotient and residual record after a high-bit-first scan with exact arithmetic. -/
open CubicHP.Machine CubicHP.Machine.Stack.Scale

private def showWord (w : Tape) := String.join (w.map fun b => if b then "1" else "0")

def main : IO Unit := do
  for m in [1,2,5,13] do
    for d in [1,3,4,11] do
      for c in [0,1] do
        for a in List.range 256 ++ [2^128+17,2^129-1,2^256+2^129+1] do
          let mut q := 0
          let mut r := 0
          let mut state := output d c 0
          for b in (Computability.encodeNat a).reverse do
            let v := if b then m else 0
            state := combine d c q r v
            let z := 2*r+v
            q := 2*q + quot d c z
            r := rem d c z
          IO.println s!"{m} {d} {c} {a} {showWord state}"
