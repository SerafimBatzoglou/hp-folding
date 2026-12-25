import CubicHP.CutWinner

/-! Export the actual three matchings and both clipped index sets.
A synthetic window of length 2n+3 fixes the track width to n. -/
open CubicHP.Ratio.Slide

def main : IO Unit := do
  for n in List.range' 1 40 do
    let k := 2*n+3
    let s : Roll := ⟨k,k,fun i => decide (k ≤ i),fun _ => 0,fun _ => 0⟩
    let c : Schedule := ⟨s,0,id⟩
    let edges := ((Grid.links n).image (fun e => 100*e.1+e.2)).sort (· ≤ ·)
    let a := (c.core false).sort (· ≤ ·)
    let b := (c.core true).sort (· ≤ ·)
    let vals := [n,c.n,a.length,b.length] ++ a ++ b ++ edges
    IO.println (String.intercalate " " (vals.map toString))
