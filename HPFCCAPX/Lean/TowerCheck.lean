import FccHP.TapePacking

/-! Exact arithmetic at small tower levels, including fields that are extensions of extensions. -/
open FccHP

def probe (n : ℕ) : IO Unit := do
  let L := Tower.ground n
  let q := 2^(2^n)
  let num := fun (x : L.F) => (L.number.symm x).val
  let get := fun k => L.number (Fin.ofNat _ k)
  IO.println s!"L {n} {num L.mark}"
  for i in [0:min 256 q] do
    for j in [0:min 16 q] do
      let x := get i
      let y := get ((17*i+31*j)%q)
      IO.println s!"A {i} {num y} {num (x+y)} {num (x*y)} {num x⁻¹}"
  for k in [0:5] do
    let m := Tape.modulus L.mark k
    let label := fun (xs : List L.F) =>
      String.intercalate "," (xs.map (fun x => toString (num x)))
    IO.println s!"M {k} {label m}"
    for i in [0:10] do
      let v : Seven.Bits (2^k) := fun j => (i*7919+23).testBit j.val
      let col := Tape.reps m v (i+1)
      let y := get (17*i+7)
      IO.println s!"P {i} {num y} {num (Tape.value y col)} {label col}"

def main : IO Unit := do
  for n in [0:4] do probe n
