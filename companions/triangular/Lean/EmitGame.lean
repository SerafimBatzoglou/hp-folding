import CubicHP.GameCompiler

/-! An ordered two-vertex test and a loop with the empty relation. -/
open CubicHP.LongCode CubicHP.Amplify

private def b := Numbering.fin 2
private def G : Game (Fin 2) (Fin 2) (Fin 2) where
  src := id
  dst _ := 1
  rel i p := if i = 0 ∧ p = (0,1) then 1 else 0

private def T := G.tests b b b

def main : IO Unit := do
  for k in List.range 1024 do
    let x : CubicHP.Clause.Assignment 10 := fun j => if k.testBit j.val then 1 else 0
    IO.println s!"J {k} {T.accepts ⟨0,by decide⟩ x}"
  for k in List.range 16 do
    let u : Proof (Fin 2) := fun p => if k.testBit (b.words.idx p).val then 1 else 0
    IO.println s!"D {k} {(decode b.order u).val}"
  for j in [: (Game.rows b b).n] do
    if hj : j < (Game.rows b b).n then
      let row := (List.finRange 10).map fun i => toString (T.address ⟨j,hj⟩ i).val
      IO.println s!"A {String.intercalate " " row}"
