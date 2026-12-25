import CubicHP

/-! Emit a lossless run representation of actual connector cells.
    The checker independently tests the reconstructed coordinates. -/
open CubicHP CubicHP.Build

private def tips : List Placed :=
  [linePart ⟨false,[]⟩ (1,1), linePart ⟨true,[2]⟩ (200,1),
   linePart ⟨false,[]⟩ (200,200), linePart ⟨true,[]⟩ (2,1),
   linePart ⟨false,[2]⟩ (2,2), linePart ⟨true,[2]⟩ (1,2)]

private def emit (p : Piece) : IO Unit := do
  let (c::cs) := p | throw (IO.userError "empty")
  let mut prev := c.2
  let mut delta : Site := 0
  let mut n := 0
  unless c.1 == .P do throw (IO.userError "nonpolar start")
  IO.println s!"start {prev.1} {prev.2.1} {prev.2.2}"
  for a in cs do
    unless a.1 == .P do throw (IO.userError "nonpolar cell")
    let d := a.2 - prev
    if d != delta && n > 0 then
      IO.println s!"{n} {delta.1} {delta.2.1} {delta.2.2}"
      n := 0
    n := n+1
    prev := a.2
    delta := d
  IO.println s!"{n} {delta.1} {delta.2.1} {delta.2.2}"

def main : IO Unit := do
  for t in tips do
    for u in tips do
      emit (Exterior.join 1 1 tips t u)
