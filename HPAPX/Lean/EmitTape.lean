import CubicHP.StackSource

/-! Emit exact tape operations, including the boundary of each stored half. -/
open CubicHP.Sim CubicHP.Machine.Stack.Simulate

private def machine : Computer where
  Λ := Unit
  M _ _ := none
  S := Finset.univ
  supports := ⟨Finset.mem_univ _,fun {_ _ _ _} _ _ => Finset.mem_univ _⟩

private def cells : ℕ → List Cells
  | 0 => [[]]
  | n+1 =>
    [] :: (cells n).flatMap fun l =>
      [none,some false,some true].filterMap fun a =>
        if a.isSome || !l.isEmpty then some (a::l) else none

private def showCells (l : Cells) : String :=
  "s" ++ String.join (l.map fun a => match a with
    | none => "_"
    | some true => "1"
    | some false => "0")

private def row (c : Row machine) : String := showCells c.l ++ " " ++ showCells c.r

def main : IO Unit := do
  for l in cells 3 do
    for r in cells 3 do
      let c : Row machine := ⟨⟨default,machine.supports.1⟩,l,r⟩
      for op in ([.move .left,.move .right,.write none,.write (some false),.write (some true)] :
          List (Turing.TM0.Stmt Symbol)) do
        IO.println (row c ++ " " ++ row (c.act c.q op))
