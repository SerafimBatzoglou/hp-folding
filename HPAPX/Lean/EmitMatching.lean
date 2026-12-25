import CubicHP.StackMatchingFamily

/-! Emit complete matching tables and decode selections, including incompatible choices. -/
open CubicHP CubicHP.Clause CubicHP.Machine CubicHP.Machine.Stack

private def text (s : Tape) := String.ofList (s.map fun b => if b then '1' else '0')

private def f (l seed : ℕ) : Formula l 7 where
  var i := ⟨(i.1.val*i.1.val+3*i.2.val+seed*i.2.val*i.2.val+seed)%6,by omega⟩
  sign i := if (i.1.val+2*i.2.val+seed)%5 < 2 then 1 else 0

private def perfect (l seed b i : ℕ) : Bool := Id.run do
  if i < 6*l then return i%2 == b
  let o := if i < 9*l then i-6*l else (i-9*l)/4
  let a := (o/3+seed)%5
  let j := if (decide (a < 2)) == (b == 1) then 0 else
    if (decide ((a+2)%5 < 2)) == (b == 1) then 1 else 2
  if i < 9*l then return o%3 == j
  let t := i-9*l
  return t/2%2 == b && o%3 != j && t%2 == (if o%3 < j then o%3 else o%3-1)

private def pick (l seed t i : ℕ) : Bool :=
  match t with
  | 0 => false
  | 1 => true
  | 2 => i < 6*l && i%2 == 0
  | 3 => i < 6*l && i%2 == 1
  | 4 => perfect l seed 0 i
  | 5 => perfect l seed 1 i
  | _ => (i*i+5*i*t+3*t+17)%127 < 57

def main : IO Unit := do
  for l in [1,2,3,4,5,6,7] do
    for seed in [:4] do
      let z := f l seed
      IO.println s!"T {l} {seed} {text (Triples.encode (Triples.toData z))}"
      for t in [:64] do
        let s := Finset.univ.filter (fun i : Fin (triples l) => pick l seed t i.val)
        IO.println s!"S {t} {text (marks s)} {text (binary (List.ofFn (assignment z s)))}"
