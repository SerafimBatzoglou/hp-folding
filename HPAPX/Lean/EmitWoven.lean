import CubicHP.StackTagBridge

/-! Emit the actual binary record states, whole physical pieces, and absolute packet indices. -/
open CubicHP CubicHP.Machine CubicHP.Machine.Stack Weave

private def text (s : Tape) := String.ofList (s.map fun b => if b then '1' else '0')

private def scans : IO Unit := do
  for d in [:8] do
    for seed in [:4^d] do
      let l := (List.range d).map fun i =>
        Gate.mk (if seed.testBit (2*i) then 2 else 0) (seed.testBit (2*i+1))
      let v := scan l
      let back := String.intercalate "," ((List.range (d+1)).map fun i => toString (returnVisit l i))
      IO.println s!"S {d} {seed} {text v.bits} {text (widths v.finish)} {back}"

private def graph (g : ℕ) : Graph g where
  ab e := (e.val,2*e.val+1)
  bc e := (e.val,3*e.val+5)
  ac e := (e.val,4*e.val+2)
  ab_inj := fun _ _ h => Fin.ext (congrArg Prod.fst h)
  bc_inj := fun _ _ h => Fin.ext (congrArg Prod.fst h)
  ac_inj := fun _ _ h => Fin.ext (congrArg Prod.fst h)

private def tags (m w seed : ℕ) (v : Vertex) : Name m w :=
  let k := match v with | .A a => 3*a | .B b => 3*b+1 | .C c => 3*c+2
  fun i j => (seed + k*k+13*k+11*i.val+i.val^2).testBit j.val

private def complete (g m w seed : ℕ) : IO Unit := do
  let h := graph g
  let t := tags m (w+1) seed
  let l := h.strands t
  IO.println s!"G {g} {m} {w+1} {seed} {text (tableBits (l.map strand))}"
  if g = 0 then
    IO.println s!"W {text (Walks.letters (h.word t))}"
  else
    for part in pieces g (K (w+1)*m) l do
      IO.println s!"W {text part}"
  for p in packetList g m do
    let a := (h.dataId t .AB p).val
    let b := (h.dataId t .BC p).val
    let c := (h.returnId t (Nat.succ_pos w) p).val
    IO.println s!"P {p.1.val} {p.2.val} {a} {b} {c}"

def main : IO Unit := do
  scans
  for (g,m,w,seed) in [(0,0,0,0),(0,3,1,1),(1,0,1,3),(1,1,0,16),
      (2,2,1,7),(3,1,2,13),(2,3,0,5),(1,2,4,31)] do
    complete g m w seed
