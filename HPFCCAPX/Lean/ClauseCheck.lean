import FccHP.ClauseFamily

/-! Emit the numbered triples and exercise both directions on small
formulas supplied by clause_check.py. A literal 2i+b tests x_i=b. -/
open FccHP.Clause

def parse (xs : Array Nat) (l : ℕ) : Formula 4 l :=
  let code := fun x : Occ l => xs[3*x.1.val+x.2.val]?.getD 0
  ⟨fun x => Fin.ofNat 4 (code x / 2), fun x => code x % 2 == 1⟩

def bits (n : ℕ) : Assignment 4 := fun i => n.testBit i.val

def digits (a : Assignment 4) : String :=
  String.join ((List.finRange 4).map (fun i => if a i then "1" else "0"))

def readSet (l : ℕ) (s : String) : Finset (Fin (21*l)) :=
  ((s.splitOn " ").filterMap fun a => do
    let i ← a.toNat?
    if h : i < 21*l then some (⟨i,h⟩ : Fin (21*l)) else none).toFinset

def main : IO Unit := do
  let input ← IO.getStdin
  for s in (← input.readToEnd).splitOn "\n" do
    if s.isEmpty then continue
    let vals := s.splitOn "|"
    let xs := (((vals.headD "").splitOn " ").filterMap String.toNat?).toArray
    let l := xs.size / 3
    let F := parse xs l
    for i in List.finRange (21*l) do
      let t := scheme F i
      IO.println s!"{t 0} {t 1} {t 2}"
    for n in List.range 16 do
      let a := bits n
      let L := selected F a (witness F a)
      IO.println s!"{(failures F a).card} {String.intercalate " " (((List.finRange (21*l)).filter (· ∈ L)).map fun i => toString i.val)}"
    for line in vals.drop 1 do
      let a := decode F (readSet l line)
      IO.println s!"{digits a} {(failures F a).card}"
