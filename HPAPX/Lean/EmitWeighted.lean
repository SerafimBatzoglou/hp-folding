import CubicHP.StackUnionBridge

/-! Small full tapes and separate exact arithmetic tests for large parameters. -/
open CubicHP CubicHP.Threshold CubicHP.BinarySource CubicHP.Machine CubicHP.Machine.Stack

private def text (s : Tape) := String.ofList (s.map fun b => if b then '1' else '0')

private def sizes (n seed : ℕ) (i : Fin n) := 1+(i.val+seed)%3

private def part (n seed : ℕ) (i : Fin n) : Graph (sizes n seed i) where
  ab e := (2*e.val+1,3*e.val)
  bc e := (3*e.val,e.val)
  ac e := (2*e.val+1,e.val)
  ab_inj := by intro a b h; have := congrArg Prod.snd h; simp at this; exact Fin.ext this
  bc_inj := fun _ _ h => Fin.ext (congrArg Prod.snd h)
  ac_inj := fun _ _ h => Fin.ext (congrArg Prod.snd h)

private def showMask (n seed : ℕ) (i : Fin n)
    (p : Finset (EdgeTriple (sizes n seed i))) : Candidate :=
  List.replicate i.val 1 ++ [0] ++ (Graphs.triangles p).map finTwoEquiv.symm

private def next {n : ℕ} (e : Fin n) (k : ℕ) : Fin n :=
  ⟨(e.val+k)%n,Nat.mod_lt _ e.pos⟩

private def emit (n seed r : ℕ) : IO Unit := do
  let s := sizes n seed
  let G := part n seed
  IO.println s!"G {n} {seed} {r} {text (Graphs.encode (Unions.graph r G))}"
  let mut p : Finset (EdgeTriple (total r s)) := ∅
  let mut mix := p
  for e in List.finRange (total r s) do
    if e.val % 5 != 1 then p := insert (e,e,e) p
    mix := insert (e,next e 1,next e 2) (insert (e,e,next e 1) mix)
  for q in [none,some ∅,some p,some mix,some (mix ∪ p)] do
    let t := optionBits Graphs.triangles q
    let rows := optionList (fun v => (Unions.collect r G (showMask n seed) v).map binary) q
    IO.println s!"B {text t} {text (tableBits rows)}"

private def arithmetic (n seed r : ℕ) : IO Unit := do
  let s := sizes n seed
  let values := (List.finRange n).map fun i =>
    s!"{Threshold.count r s i} {offset (weight r s) i}"
  IO.println s!"N {n} {seed} {r} {total r s} {String.intercalate " " values}"

def main : IO Unit := do
  for p in [(0,0,1),(1,0,1),(1,2,1),(2,1,1),(3,0,0),(3,0,1),(3,2,1)] do
    emit p.1 p.2.1 p.2.2
  for n in [:6] do
    for seed in [:3] do
      for r in [0,1,2,3,7,4096] do
        arithmetic n seed r
