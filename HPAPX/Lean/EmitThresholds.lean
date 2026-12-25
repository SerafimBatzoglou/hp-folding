import CubicHP.StackRetrieval

/-! Exercise the row decompositions using short observations with a deliberately nonfinal output. -/
open CubicHP CubicHP.Wires.Layout CubicHP.BinarySource CubicHP.Machine
open CubicHP.Machine.Stack.Pins (flagVar)

private def readAt (n i : ℕ) : Fin (bits n) :=
  ⟨i % (bits n),Nat.mod_lt _ (pos n)⟩

private def observe {n : ℕ} (j : Fin (n+1)) (i : ℕ) : Gen (Fin (bits n)) := fun m ρ =>
  let k := ρ (readAt n i)
  ⟨[⟨k,k,operation (fun b _ => decide (i < j.val) && b)⟩,
    ⟨m,m,operation (fun b _ => !b)⟩],m⟩

private def sample {n : ℕ} (w c mode : ℕ) (j : Fin (n+1)) : Gen (Fin (bits n)) :=
  let x := Hardware.start n
  let ok := expr (.gate (operation (fun b _ => decide (j.val % 2 = 0) || !b))
    (.var (readAt n (j.val-1))) (.var x))
  let scan := fun m ρ =>
    if c / 2^w = 0 then
      Block.mk (sequenceRows x (observe j) c w 2 m ρ) (m+w*2+w)
    else constant x true m ρ
  join (· && ·) ok
    (join (fun b _ => Wires.interpret (mode != 0) 1 (if mode == 2 then 0 else 1) b)
      scan (constant x false))

private def run (n w c mode : ℕ) : IO Unit := do
  let v := sample (n := n) w c mode
  let p := 5 + digits w c 2
  let m := bits n
  let l := List.finRange (n+1)
  let rows := l.flatMap (leftRows flagVar v p m slot) ++
    (v 0 (indexBlock p m (n+1)) slot).rows ++ l.reverse.flatMap (rightRows flagVar p m slot)
  IO.println s!"C {n} {w} {c} {mode} {rows.length}"
  for g in rows do
    IO.println s!"G {g.left} {g.right} {(g.op 0 0).val}{(g.op 0 1).val}{(g.op 1 0).val}{(g.op 1 1).val}"

def main : IO Unit := do
  for n in [:5] do
    for mask in [:2^(bits n)] do
      let a : Clause.Assignment (bits n) := fun k => if mask.testBit k.val then 1 else 0
      let flags := (binary (List.ofFn a)).drop n
      let data := BinarySource.extract n a
      IO.println s!"R {n} {mask} {Stack.firstIndex flags} x{String.join (data.map (fun b => toString b.val))}"
    for w in [:5] do
      for c in [:2^w+2] do
        for mode in [:3] do
          run n w c mode
