import CubicHP.IntervalRules

/-! Emit the eligible fixed physical rules and prices as seen by Lean.
The independent Python check uses the original tile optimizer. -/
open CubicHP.Ratio.Frontier.Interval

def main : IO Unit := do
  for l in [false,true] do
    for h in [false,true] do
      for (k,p) in book l h do
        let ns := masks k
        IO.println (String.intercalate " " (([l.toNat,h.toNat,k,p,(regular ns).toNat] ++ ns).map toString))
