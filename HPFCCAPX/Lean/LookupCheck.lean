import FccHP.PacketRecovery

/-! Synthetic coordinate probes for the executable decoder. The Python
driver computes addresses independently from the paper's templates. -/
open FccHP FccHP.Seven

private def endpointPair (offset : ℕ) : EdgeData 2 4 1 :=
  fun _ z =>
    (fun t => (z.val + t.val + offset)%2 == 1,
     fun t => decide ((z.val + t.val + offset)%4 ≥ 2))

private def fixture : Family 2 4 1 :=
  ⟨endpointPair 0,endpointPair 1,endpointPair 2⟩

private def site (changes : List (ℕ × ℕ × ℕ)) (n : ℕ) : Site :=
  match changes.find? (fun a => a.1 == n) with
  | some (_,x,y) => (2*(x : ℤ),2*(y : ℤ),0)
  | none => (2*(n : ℤ),2*(n : ℤ)*n,0)

private def key (x : Side 1 4) := toString (4*x.1.val+x.2.val)

private def run (points : ℕ → Site) : IO Unit := do
  for j in List.finRange 4 do
    let i : Inner 1 4 := (0,j)
    let D := fixture
    let pair := D.candidate (by decide) points i
    IO.println (match pair with
      | some (l,r) => key l ++ "/" ++ key r
      | none => "-")
    for z in List.finRange 2 do
      for t in [Test.A ((D.pair i).1 z),.B false,.B true,.C ((D.pair i).2 z)] do
        let hit := D.lookup (by decide) points i z t
        IO.println ((hit.map key).getD "-")

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let mut changes : List (ℕ × ℕ × ℕ) := []
    for trip in line.trimAscii.toString.splitOn " " do
      if !trip.isEmpty then
        match (trip.splitOn ",").map String.toNat? with
        | [some a,some b,some c] => changes := (a,b,c)::changes
        | _ => throw (IO.userError "bad coordinate")
    run (site changes)
