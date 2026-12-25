import FccHP.ScanMain

/-! Run the actual expression interpreter. The checker consumes two binary strings per row. -/
open FccHP.Scan FccHP.Scan.Program

def bits (s : String) := s.toList.filterMap fun c =>
  if c = '1' then some true else if c = '0' then some false else none

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let u := bits line
    let a := bits (← stream.getLine)
    let e := fun _ => 0
    let v := verifier.eval u a e
    -- The proof-level charge recomputes subexpressions. Sample it on short inputs.
    let c := if u.length ≤ 2 then verifier.charge u a e else 0
    IO.println s!"{v} {c}"
