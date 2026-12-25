import CubicHP.RowProof

/-! Export every paid recipe for comparison with the original implementation. -/
open CubicHP.Ratio.Frontier.Interval.Opt CubicHP.Ratio.Frontier.Interval.Edit

def main : IO Unit := do
  for p in catalogue false false do
    let r := recipe p.tag
    let name := ((reprStr r.route).splitOn ".").getLast!
    let fields := [r.anchor, r.bonus, r.direct.toNat, r.padLong.toNat] ++ r.deleted
    IO.println (String.intercalate " " (name :: toString p.tag :: fields.map toString))
