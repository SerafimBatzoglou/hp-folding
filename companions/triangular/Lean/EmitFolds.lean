import CubicHP.BitTransfer

/-! All exact-width bit strings on short words, plus selected longer cases. -/
open CubicHP CubicHP.Direction

private def digits (n mask : ℕ) : BinarySource.Candidate :=
  (List.range n).map fun i => if mask.testBit i then 1 else 0

def main : IO Unit := do
  for n in [:6] do
    for w in (if n < 5 then List.range (2^n) else [0,17,21,31]) do
      let I := hp (digits n w)
      let mut output := ""
      for k in [:2^(3*(n-1))] do
        let y := digits (3*(n-1)) k
        output := output ++ (if I.feasible y then toString (I.value y) else "-")
      IO.println s!"{n} {w} {output}"
