import CubicHP.TrackTileCases

/-! Emit the disjoint tag classes for a physical shape check. -/
open CubicHP.Ratio.Frontier.Interval.Edit

def main : IO Unit := do
  for ks in [settled,pairs,triples,flexible] do
    IO.println (String.intercalate " " (ks.map toString))
