import CubicHP.StackCheckedFold

/-! Both validity predicates, signed coordinates and binary scores for independently checked folds. -/
open CubicHP CubicHP.Machine CubicHP.Machine.Stack CubicHP.BinarySource

private def text (s : Tape) := if s.isEmpty then "-" else
  String.ofList (s.map fun b => if b then '1' else '0')

private def digits (n mask : ℕ) : Candidate :=
  (List.range n).map fun i => if mask.testBit i then 1 else 0

private def emit (s y : Candidate) : IO Unit := do
  let w := Direction.word s
  let n := w.length - 1
  let raw := text (NPComplete.CookLevin.pairBits (binary s) (binary y))
  let a := decide (Walks.correct y n)
  let b := decide (Walks.ok w y)
  match Direction.decode w y with
  | none => IO.println s!"{raw} {a} {b} reject"
  | some f =>
    let pts := (List.finRange w.length).map fun i =>
      let v := Walks.point w y i
      s!"{v.1},{v.2.1},{v.2.2}"
    let score := text (Computability.encodeNat f.score)
    IO.println s!"{raw} {a} {b} ok {score} {String.intercalate " " pts}"

private def snake (n : ℕ) (mirror : Bool) : Candidate := Id.run do
  let mut y : Candidate := []
  for j in [:n*n*n-1] do
    let sy := if (j/n/n)%2 == 1 then 1 else 0
    let sx := if ((j/n)%2 == 1) != mirror then 1 else 0
    let d := if (j+1)%(n*n) == 0 then [1,0,0]
      else if (j+1)%n == 0 then [0,1,sy] else [0,0,sx]
    y := y ++ d
  return y

def main : IO Unit := do
  for n in [:7] do
    let width := 3*(n-1)
    for b in [:2^width] do
      emit (digits n (17*b+13)) (digits width b)
    for l in [:9] do
      if l != width then
        for b in [:2^l] do
          emit (digits n (b+1)) (digits l b)
  for n in [2,3,4] do
    let s : Candidate := List.replicate (n*n*n) 1
    for mirror in [false,true] do
      let y := snake n mirror
      emit s y
      emit (digits (n*n*n) 0xD5A5176C2347A9CC) y
      emit s (y.dropLast ++ [if y.getLast? == some 1 then 0 else 1])
      emit s (y.dropLast.dropLast.dropLast ++ [1,1,0])
