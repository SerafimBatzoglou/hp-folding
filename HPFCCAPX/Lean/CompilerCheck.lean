import FccHP.CompiledBounds

/-! A compact executable fixture. Export the actual signed visits,
without materializing the enormous P spacers in the final word. -/
open FccHP FccHP.Seven

private def endpointPair (offset : ℕ) : EdgeData 2 4 1 :=
  fun _ z =>
    (fun t => (z.val + t.val + offset)%2 == 1,
     fun t => decide ((z.val + t.val + offset)%4 ≥ 2))

private def fixture : Family 2 4 1 :=
  ⟨endpointPair 0,endpointPair 1,endpointPair 2⟩

private def signedRow (a : Tag 432) : String :=
  (if a.plus then "" else "-") ++ toString (a.idx.val+1)

def main : IO Unit := do
  for xs in fixture.lists (by decide) do
    IO.println (String.intercalate " " (xs.map signedRow))
