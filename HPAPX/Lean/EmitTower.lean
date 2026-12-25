import CubicHP.ExplicitReduction

/-! Exercise the actual tower encoder at small levels, including zero,
    and concatenate through the witness codec. -/
open CubicHP CubicHP.Clause

private def symbols (i j k : ℕ) (limit : ℕ) : IO Unit := do
  let t := 2^i
  let n := 2^j
  let w := t*(k+1)+3
  let fn := Tower.level i j (t := t) (u := n) (w := w) (k := k) rfl rfl (by unfold w; omega)
  for mask in List.range (2^n) do
    for p in List.range (min limit (2^t)) do
      let port : Fin (2^t) := ⟨p%(2^t),Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      let output := fn ((fun a => mask.testBit a.val),port)
      let line := String.join ((List.finRange w).map fun b => if output b then "1" else "0")
      IO.println s!"code {t} {n} {k} {mask} {p} {line}"

private def witness (d : ℕ) (pos : 0 < d) : IO Unit := do
  let codec := Tower.codec pos
  let q := Tower.size d
  for m in List.range (2^d) do
    let b : Assignment d := fun i => if m.testBit i.val then 1 else 0
    let original := Array.ofFn (codec.encode b)
    let txt := String.join (original.toList.map fun v => toString v.val)
    IO.println s!"word {d} {m} {txt}"
    for start in [0,q+1,q*q-1] do
      let changed (i : Fin (Tower.length d)) :=
        let v := original[i.val]'(by simp [original])
        if (i.val + start) % (q*q) < (q*q-1)/32 then neg v else v
      let a := codec.decode changed
      for j in List.finRange d do
        unless a j == b j do throw (IO.userError s!"witness error at {d} {m} {start} {j}")

def main : IO Unit := do
  symbols 1 1 2 4
  symbols 2 2 2 16
  symbols 3 2 3 4
  witness 1 (by decide)
  witness 2 (by decide)
  witness 3 (by decide)
