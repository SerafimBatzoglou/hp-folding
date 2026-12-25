import FccHP.TestSymbolFamily

/-! Emit the truth-table reduction for two tests of a specified width.
A line gives width, two truth-table masks, and the queried variable IDs. -/
open FccHP.Test

def instanceOf (w : ℕ) (xs : Array Nat) : FccHP.Test.System 4 2 w where
  name i j := Fin.ofNat 4 (xs[3+w*i.val+j.val]?.getD 0)
  accepts i p :=
    let n := (List.finRange w).foldl (fun n j => n+(p j).toNat*2^j.val) 0
    (xs[1+i.val]?.getD 0).testBit n

def digits {v : ℕ} (a : Fin v → Bool) :=
  String.join ((List.finRange v).map (fun i => if a i then "1" else "0"))

def alphabet (i : Fin 3) := i.val + 1

def codec := Symbols.letters alphabet 2 (by decide) (by decide)

def symbolChecks : Symbols.Checks (fun i => Fin (alphabet i)) 3 2 where
  name i j := if j = 0 then i else 2
  accepts i u := (u 0).val + (u 1).val == i.val

def main : IO Unit := do
  for mask in List.range 64 do
    let b : Fin (3*2) → Bool := fun i => mask.testBit i.val
    let a := Symbols.decode codec b
    let f := failures (Symbols.flatten codec symbolChecks) b
    let e := Symbols.encode codec a
    IO.println s!"{(a 0).val} {(a 1).val} {(a 2).val} {digits e} {f.card}"
  let inputFile ← IO.getStdin
  for s in (← inputFile.readToEnd).splitOn "\n" do
    if s.isEmpty then continue
    let xs := ((s.splitOn " ").filterMap String.toNat?).toArray
    let w := xs[0]?.getD 0
    let T := instanceOf w xs
    let F := build T
    for k in List.finRange (FccHP.Test.length 2 w) do
      let lit := fun d => 2*(F.name (k,d)).val + (F.sign (k,d)).toNat
      IO.println s!"{lit 0} {lit 1} {lit 2}"
    for j in List.range 16 do
      let a := fun i : Fin 4 => j.testBit i.val
      let b := extend T a
      let r := restrict 2 w b
      IO.println s!"{digits b} {digits r} {(failures T r).card} {(FccHP.Clause.failures F b).card}"
