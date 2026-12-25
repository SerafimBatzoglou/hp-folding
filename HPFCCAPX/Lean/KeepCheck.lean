import FccHP.KeepSource

/-! Export all transitions of the retention wrapper for every possible simulated action.
    The independent interpreter supplies actions of the simulated machine. -/
open FccHP FccHP.Source FccHP.Keep Turing

def variant (m : ℕ) : Device where
  Λ := Unit
  M := fun _ _ => match m with
    | 0 => none
    | 1 => some ((),.move .left)
    | 2 => some ((),.move .right)
    | 3 => some ((),.write none)
    | 4 => some ((),.write (some false))
    | _ => some ((),.write (some true))
  S := Finset.univ
  supports := ⟨Finset.mem_univ _,fun _ _ => Finset.mem_univ _⟩

def name : Phase Unit → String
  | .scan => "scan"
  | .skip => "skip"
  | .erase => "erase"
  | .advance => "advance"
  | .finalMove => "last"
  | .run _ => "run"
  | .mark => "mark"
  | .back => "back"
  | .fill => "fill"
  | .rewind => "rewind"
  | .stop => "stop"

def sym : Symbol → String
  | none => "_"
  | some true => "1"
  | some false => "0"

def showAction : TM0.Stmt Symbol → String
  | .move .left => "L"
  | .move .right => "R"
  | .write b => sym b

def main : IO Unit := do
  let phases : List (Phase Unit) := [.scan,.skip,.erase,.advance,.finalMove,
    .run (),.mark,.back,.fill,.rewind,.stop]
  for m in [0:6] do
    for q in phases do
      for s in [none,some false,some true] do
        let result := match driver (variant m) q s with
          | none => "- -"
          | some (q',cmd) => s!"{name q'} {showAction cmd}"
        IO.println s!"{m} {name q} {sym s} {result}"
