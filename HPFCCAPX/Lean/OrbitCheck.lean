import FccHP.GraphTapeMachine

/-! Export controller transitions and concrete logarithm states for independent interpretation. -/
open FccHP FccHP.Source FccHP.Orbit Turing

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
  | .test => "test"
  | .start => "start"
  | .finish => "finish"
  | .run _ => "run"
  | .stop => "stop"

def sym : Symbol → String
  | none => "_"
  | some true => "1"
  | some false => "0"

def showAction : TM0.Stmt Symbol → String
  | .move .left => "L"
  | .move .right => "R"
  | .write b => sym b

def bits (xs : List Bool) := String.ofList (xs.map fun b => if b then '1' else '0')

def main : IO Unit := do
  let phases : List (Phase Unit) := [.test,.start,.finish,.run (),.stop]
  for m in [0:6] do
    for q in phases do
      for s in [none,some false,some true] do
        let result := match loop (variant m) q s with
          | none => "- -"
          | some (q',cmd) => s!"{name q'} {showAction cmd}"
        IO.println s!"{m} {name q} {sym s} {result}"
  for m in [0:131] do
    let raw := Format.unaries (m%7) ++ Format.unaries (m%11) ++ Format.unaries m ++ [false,true]
    IO.println s!"input {m} {bits (Halve.attach raw)} {bits (Halve.seed ([],Halve.third raw))}"
    for i in [0:Nat.clog 2 m] do
      let x := (Format.unaries i,Format.unaries (Halve.left m i))
      IO.println s!"next {m} {i} {bits (Halve.tick x)}"
