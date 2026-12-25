import CubicHP.StackPrograms

/-! Emit the actual marker remover and the four-stack output program for independent replay. -/
open CubicHP.Machine CubicHP.Machine.Stack

private def symbol : Option Bool → String
  | none => "_"
  | some false => "0"
  | some true => "1"

private def inst : Option (Fin 5 × Turing.TM0.Stmt (Option Bool)) → String
  | none => "stop"
  | some (i, .move .left) => s!"{i} L"
  | some (i, .move .right) => s!"{i} R"
  | some (i, .write b) => s!"{i} W{symbol b}"

private def port : Port → String
  | .data => "D"
  | .work => "W"
  | .frame => "F"
  | .aux => "A"

private def listing : Code → String
  | .skip => "skip"
  | .put k b => "put " ++ port k ++ " " ++ symbol (some b)
  | .seq p q => "seq " ++ listing p ++ " " ++ listing q
  | .read k again body =>
    let branch := fun a => symbol (some (again a)) ++ " " ++ listing (body a)
    "read " ++ port k ++ " " ++ branch none ++ " " ++
      branch (some false) ++ " " ++ branch (some true)

def main : IO Unit := do
  for i in List.finRange 5 do
    for a in [none,some false,some true] do
      IO.println s!"{i} {symbol a} {inst (Trim.machine i a)}"
  IO.println (listing finish)
  IO.println (listing (prepend [true,false,true,false]))
  for p in [left,right,cat,fork (prepend [false]) (prepend [true,false]),
      conditional (prepend [true]) (prepend [false,false]),again .skip,
      carry ;;ₛ send .work .data] do
    IO.println (listing p)
