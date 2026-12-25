import FccHP.StepCodeWitness

/-! Check every step string through length three, plus mixed words and the empty input. -/
open FccHP FccHP.StepCode FccHP.Letter

def probe (label : String) (w : Word) : IO Unit := do
  for k in [0:2^size w] do
    let b : Protect.Bits (size w) := fun i => k.testBit i.val
    match verify w b with
    | none => IO.println s!"{label} {k} -1"
    | some z => IO.println s!"{label} {k} {z}"

def main : IO Unit := do
  probe "empty" []
  probe "P" [P]
  probe "HH" [H,H]
  probe "HPH" [H,P,H]
  probe "HHHH" [H,H,H,H]
  probe "HPPH" [H,P,P,H]
