import CubicHP.StackPrograms

/-! Emit canonical requests and scan the two integers back from binary. -/
open CubicHP CubicHP.Machine CubicHP.Machine.Stack

private def scan (x : ℕ) :=
  let w := Computability.encodeNat x
  (Scan.read w w.length).total

def main : IO Unit := do
  for a in [:64] do
    for b in [:64] do
      let p := a+1
      let q := b+1
      have u : 0 < (p : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have v : 0 < (q : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      let r : Ratios.Factor := ⟨1 + (p:ℚ)/q, lt_add_of_pos_right _ (div_pos u v)⟩
      let w := String.join ((request r).map fun bit => if bit then "1" else "0")
      let s := scan r.val.num.toNat
      let t := scan r.val.den
      IO.println s!"{p} {q} {w} {s} {t} {Ratios.precision 7 r}"
