import CubicHP.StackCompileSource

/-! Binary formats for the circuit and ternary problem machines on all small gate tables. -/
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Machine.Stack.Layout
open CubicHP.Amplify

private def showBits (s : Tape) : String :=
  String.ofList (s.map fun b => if b then '1' else '0')

private def tables : ℕ → List (List Tape)
  | 0 => [[]]
  | n+1 =>
    let inputs : List Tape :=
      [[],[false],[true],[false,false],[false,true],[true,false],[true,true]]
    let smaller := tables n
    inputs.flatMap fun a => smaller.map (a :: ·)

private def exampleCircuit (seed : ℕ) : (n g : ℕ) → Circuit (n+1)
  | n, 0 => .out ⟨(2*seed+n)%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  | n, g+1 =>
    let l : Fin (n+1) := ⟨(seed+g)%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
    let r : Fin (n+1) := ⟨(3*seed+2*g+1)%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
    let op := fun a b : CubicHP.Clause.Bit => if (seed+g).testBit (2*a.val+b.val) then 1 else 0
    .gate ⟨l,r,op⟩ (exampleCircuit seed (n+1) g)

def main : IO Unit := do
  for d in [:5] do
    for l in tables d do
      IO.println s!"T {showBits (tableBits l)}"
  for n in [:4] do
    for g in [:5] do
      for seed in [:16] do
        let p : Input := ⟨n+1,exampleCircuit seed n g⟩
        IO.println s!"C {showBits (circuitBits p)} {showBits (problemBits p.2.compile.problem)}"
        for v in [:2^(n+1+g)] do
          let state : p.2.compile.problem.State := fun i => if v.testBit i.val then 1 else 0
          IO.println s!"P {showBits (binary (projection ⟨p,state⟩))}"
