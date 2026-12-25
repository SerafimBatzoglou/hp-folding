import CubicHP.StackBoundedFamily

/-! Check the actual signed split formula at original rows and selected consistency rows. -/
open CubicHP CubicHP.Amplify CubicHP.Clause CubicHP.Machine.Stack

private def sample : Problem where
  rows := 1
  vars := 4
  pos := by decide
  data := {
    address _ d := if d = 0 then 2 else 0
    accepts _ a := decide ((a 0).val + 2*(a 1).val + 3*(a 2).val ≥ 3) }

private def row {n m : ℕ} (F : Formula n m) (c : Fin n) : IO Unit := do
  let record := (List.finRange 3).map fun i => s!"{(F.var (c,i)).val} {(F.sign (c,i)).val}"
  IO.println s!"{c.val} {String.intercalate " " record}"

private def bits {n : ℕ} (a : Assignment n) :=
  String.join ((List.ofFn a).map (fun i => toString i.val))

def main : IO Unit := do
  let n := sample.rows * Constraint.factor 3
  let d := Mix.degree
  let f := Constraint.formula sample.data
  let g := Forms.reduced sample
  for j in List.finRange n do
    row f j
    row g (Edges.original j)
  for k in List.finRange (n*3) do
    for p in [0,257,1303595175207124,d-1,d,d+257,d*d-1] do
      let a : Fin (Mix.degree * Mix.degree) := ⟨p % (d*d),Nat.mod_lt _ (by decide +kernel)⟩
      let e := finProdFinEquiv (k,a)
      for b in List.finRange 2 do
        row g (Edges.extra n e b)
  for t in [:128] do
    let y : Assignment (n*3) := fun i =>
      if t = 0 then 0 else if t = 1 then 1 else
        if (i.val*i.val*t+3*i.val+17*t+11)%257 < 128 then 1 else 0
    IO.println s!"V {t} {bits (Edges.round f y)} {bits ((Forms.convert sample).back y)}"
