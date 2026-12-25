import CubicHP.StackSymbolBridge

/-! Cross-check mixed-radix descent with the original full numbering on small code families. -/
open CubicHP CubicHP.Code CubicHP.Machine.Stack.Coding

private def text {m : ℕ} (f : Fin m → Bool) : String :=
  String.ofList (List.ofFn fun j => if f j then '1' else '0')

private def graph (g : ℕ) : Graph g where
  ab e := (e.val,e.val%3)
  bc e := (e.val,2*e.val+1)
  ac e := (e.val%2,e.val)
  ab_inj := fun _ _ h => Fin.ext (congrArg Prod.fst h)
  bc_inj := fun _ _ h => Fin.ext (congrArg Prod.fst h)
  ac_inj := fun _ _ h => Fin.ext (congrArg Prod.snd h)

private def toy (r : ℕ) : Family r := fun i x j =>
  let k := 2*j.val+(x.2.val%2)
  let a := if h : k < bits r (i+1) then x.1 ⟨k,h⟩ else false
  a ^^ x.2.val.testBit j.val

private def initial (r h n : ℕ) (_ : Vertex) (m : Fin n) : Alphabet r h :=
  fun j => (7+13*m.val).testBit j.val

private def leafCase (r h n : ℕ) (j : Fin (count r h n)) : IO Unit := do
  let γ := toy r
  let start := initial r h n
  let a := source r h n j
  let y := start (.A 0) a
  let full := cascade γ h n start (.A 0) j
  let localPath := atLevel γ j.val y 0
  let digits := (List.range h).reverse.map fun i => toString (digit r i j.val).val
  IO.println s!"L {r} {h} {n} {j.val} {a.val} {String.intercalate "," digits} {text full} {text localPath}"

private def roots (g : ℕ) : IO Unit := do
  let G := graph g
  for v in G.endpoints ++ [.A 128,.B 128,.C 128] do
    IO.println s!"V {g} {vertex v} {G.endpoints.idxOf v} {text (G.label 2 v)}"

private def sizeCase (r g : ℕ) : IO Unit := do
  let h := height r g
  IO.println s!"H {r} {g} {h} {scale r h} {bits r h} {packets r g}"

def main : IO Unit := do
  for r in [2,3,4,8,16,4096] do
    for g in [0,1,2,3,7,63,64,65,12345] do
      sizeCase r g
  let n := 2^256/6
  for g in [n-1,n,n+1,n+2,2^257,2^512] do
    sizeCase 2 g
  for g in [0,1,2,3,5,8,13] do
    roots g
  for (r,h,n) in [(1,4,3),(2,1,2),(2,2,2),(3,1,3)] do
    for j in List.finRange (count r h n) do
      leafCase r h n j
  let t := count 2 3 3
  for k in [0,1,15,16,17,4095,4096,4097,2^43-1,2^43,2^44,2^45,t-1] do
    if a : k < t then
      leafCase 2 3 3 ⟨k,a⟩
