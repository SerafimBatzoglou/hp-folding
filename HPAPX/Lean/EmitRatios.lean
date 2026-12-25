import CubicHP

/-! Exercise the same rational arithmetic with finite test ordinates. -/
open CubicHP.Ratios

private def height (i : ℕ) := 3*i + i/2

def main : IO Unit := do
  for A in [1,2,5,17] do
    for i in List.range 12 do
      for j in List.range 12 do
        let a := i+1
        let b := j+1
        have pa : 0 < (a : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        have pb : 0 < (b : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        let x : Factor := ⟨1 + (a : ℚ)/b,lt_add_of_pos_right _ (div_pos pa pb)⟩
        let y := ratio A height x
        let z := reverse A height x
        IO.println s!"{A} {a} {b} {precision A x} {y.num} {y.den} {z.num} {z.den}"
