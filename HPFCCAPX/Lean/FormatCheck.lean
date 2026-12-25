import FccHP.FormatFactor

/-! Evaluate independently supplied strings for the circuit parser and the loose-factor maps. -/
open FccHP FccHP.Format

def showBits (xs : Data) : String := String.ofList (xs.map fun x => if x then '1' else '0')

def inspectCode (a : Data) : String :=
  match Input.parse a with
  | none => "malformed"
  | some x =>
    match validate a with
    | none => "rejected"
    | some _ =>
      let d := match x.mode with | .maximize => "max" | .minimize => "min"
      let v := x.obj.value x.baseline
      let w := instanceMap (b := 2) (R := 2) le_rfl (by decide) a
      let y := solutionMap (b := 2) (R := 2) le_rfl (by decide) a [true]
      s!"{d} {v} {showBits w} {showBits y}"

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let s ← stream.getLine
    if s.isEmpty then break
    let bits := s.trimAscii.toString.toList.map (· == '1')
    IO.println (inspectCode bits)
