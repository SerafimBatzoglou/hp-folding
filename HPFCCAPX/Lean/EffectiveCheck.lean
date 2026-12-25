import FccHP.EffectiveMain

/-! A tractable second ladder exercises both conversion directions on raw natural pairs. -/
open FccHP.Effective

def alt : Breaks
  | 0 => (1,2)
  | i+1 => (1,2^(2*i+2))

def main : IO Unit := do
  for a in [1:81] do
    for b in [1,2,3,4,5,7,8,16,27,31,32,63,64,127,128] do
      let x := (a,b)
      let y := transform (leftEdge 4) alt x
      let z := transform alt (leftEdge 4) x
      IO.println s!"{a} {b} {y.1} {y.2} {z.1} {z.2} {plan 4 x} {find alt x}"
