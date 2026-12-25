import CubicHP.StackGameLabels

/-! Inspect selected actual rows of a 402,653,184-row compiled game without materializing it. -/
open CubicHP CubicHP.LongCode CubicHP.Amplify CubicHP.Machine.Stack

private def b := Numbering.fin 2

private def G : Game (Fin 2) (Fin 2) (Fin 2) where
  src i := if i = 0 then 1 else 0
  dst _ := 0
  rel i p := if i = 0 then (if p = (1,0) then 1 else 0)
    else if p.1 = p.2 then 1 else 0

private def P := G.compile b b b

private def bits (x : Machine.Tape) :=
  String.ofList (x.map fun a => if a then '1' else '0')

private def emitRow (r : ℕ) : IO Unit := do
  if h : r < P.rows then
    let j : Fin P.rows := ⟨r,h⟩
    let addr := P.data.address j
    let values := patternBits (P.data.accepts j)
    IO.println s!"T {r} {addr 0} {addr 1} {addr 2} {bits values}"
  else
    throw (IO.userError "row index out of bounds")

def main : IO Unit := do
  let code := Games.encoded (fun _ : Unit => b) (fun _ => b) b (fun _ => G) ()
  IO.println s!"G {P.rows} {P.vars} {bits code}"
  for i in [:1024] do
    for j in [:12] do
      emitRow ((((7919*i+53)%32768)*1024+i)*12+j)
  for t in [0,16383,16384,32767] do
    for i in [0,1,3,21,218,553,1023] do
      for j in [:12] do
        emitRow ((t*1024+i)*12+j)
  for mask in [:256] do
    for high in [false,true] do
      let y : P.State := fun i =>
        if (if i.val < 8 then mask.testBit i.val else high) then 1 else 0
      let z := G.back b b b y
      IO.println s!"D {mask} {high} {bits (Games.labels b [z 0,z 1])}"
