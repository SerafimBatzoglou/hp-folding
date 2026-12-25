import CubicHP.TowerLevels

/-! Export products and generator actions in the literal coordinate order of the ground chart. -/
open CubicHP

private def rows (i : ℕ) : IO Unit := do
  let t := 2^i
  let f := Tower.ground i
  let input := fun (v : ℕ) => f.coords.symm (fun j => if v.testBit j.val then 1 else 0)
  let text := fun v : f.E => String.ofList (List.ofFn fun j => if f.coords v j = 0 then '0' else '1')
  let z := f.x
  let inv := z⁻¹
  for a in [:2^t] do
    let u := input a
    IO.println s!"R {t} {a} {text (z*u)} {text (inv*u)}"
    for b in [:if t ≤ 4 then 2^t else 4] do
      let c := if t ≤ 4 then b else [0,255,129,(37*a+19)%256][b]!
      IO.println s!"M {t} {a} {c} {text (u*input c)}"

def main : IO Unit := do
  for i in [:4] do
    rows i
