import CubicHP.LayoutThreshold

/-! Compare independent flat block construction with the original ternary compiler. -/
open CubicHP CubicHP.Wires

private def emit (d : Device (Fin 4)) (gen : Layout.Gen (Fin 4)) : IO Unit := do
  let b := gen 4 Layout.slot
  let P := (d.build id).compile.problem
  IO.println s!"B 4 {b.rows.length} {b.out}"
  if P.rows != b.rows.length + 1 || P.vars != 4 + b.rows.length then
    throw (IO.userError "shape mismatch")
  for j in List.finRange P.rows do
    if let some g := b.rows[j.val]? then
      IO.println s!"G {g.left} {g.right} {(g.op 0 0).val}{(g.op 0 1).val}{(g.op 1 0).val}{(g.op 1 1).val}"
    let a := P.data.address j
    let table := String.join ((List.range 8).map fun k =>
      let z : Clause.Assignment 3 := fun i => if k.testBit i.val then 1 else 0
      if P.data.accepts j z then "1" else "0")
    IO.println s!"P {(a 0).val} {(a 1).val} {(a 2).val} {table}"

private def wire (i : ℕ) : Expr (Fin 4) := .var ⟨i%4,by omega⟩

def main : IO Unit := do
  for mode in [false,true] do
    for (u,v) in [(1,1),(5,2),(7,3),(3,7),(121,100)] do
      for seed in [:16] do
        let d := Device.test 0 mode u v seed 4 (Device.last ∘ wire)
        let g := Layout.compare 0 4 (limit mode u v seed) (Layout.expr ∘ wire)
        emit d (Layout.join (fun x _ => interpret mode u seed x) g (Layout.constant 0 false))
  for table in [:16] do
    let result := fun i : ℕ => Device.constant (0 : Fin 4) (table.testBit i)
    let b := fun i : ℕ => Layout.constant (0 : Fin 4) (table.testBit i)
    emit (Device.choose (Device.last ∘ wire) result (result 0) (List.range 4))
      (Layout.choose (Layout.expr ∘ wire) b (b 0) (List.range 4))
  for k in [:8] do
    let f : Bool → Expr (Fin 4) := fun x =>
      if k.testBit x.toNat then wire k else Expr.both (wire (k+1)) (wire (k+2))
    let t : Expr Bool := .var (k.testBit 2)
    emit ((Device.last t).before 0 [true,false,true] (by decide) f)
      (Layout.before (Layout.expr t) 0 [true,false,true] f)
