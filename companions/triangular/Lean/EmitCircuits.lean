import CubicHP.AmplifyConstants

/-! Validate every binary truth table pair with repeated addresses,
    output aliases and unconstrained input bits. -/
open CubicHP CubicHP.Clause CubicHP.Amplify

private def gate {n : ℕ} (m : ℕ) (i j : Fin n) : Gate n where
  left := i
  right := j
  op a b := if m.testBit (a.val+2*b.val) then 1 else 0

private def trial (a b : ℕ) (kind : Fin 3) : Circuit 2 :=
  match kind.val with
  | 0 => .gate (gate a 0 1) (.gate (gate b 0 2) (.out 0))
  | 1 => .gate (gate a 1 1) (.gate (gate b 0 0) (.out 0))
  | _ => .gate (gate a 1 0) (.gate (gate b 0 1) (.out 1))

private def digits (n m : ℕ) : Assignment n := fun i => if m.testBit i.val then 1 else 0

def main : IO Unit := do
  for a in List.range 16 do
    for b in List.range 16 do
      for kind in List.finRange 3 do
        let T := trial a b kind
        let P := T.compile
        let table := String.join ((List.range 4).map fun m =>
          if T.run (digits 2 m) then "1" else "0")
        let rows := (List.range 16).map fun m =>
          let y := digits P.problem.vars m
          let x := P.values y
          s!"{(x 0).val}{(x 1).val}{P.problem.errors y}"
        IO.println s!"{a} {b} {kind.val} {table} {String.intercalate " " rows}"
