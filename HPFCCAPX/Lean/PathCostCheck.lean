import FccHP.PathCostForward

/-! Small and boundary-case instances for height jumps and index descent.
The toy child rule records the two visited ports at distinct word offsets. -/
open FccHP Coding

def toy : Rules 2 := fun i p j =>
  if j.val < 8 then p.2.val.testBit j.val
  else if h : j.val-8 < width 2 (i+1) then p.1 ⟨j.val-8,h⟩ else false

def init (a : Address 2 2) : PathCost.Node 2 := ⟨2,fun _ => false,a⟩

def run (a : Address 2 2) := PathCost.Node.walk toy (init a) 2

def pack (b : Format.Data) := b.foldr (fun x y => x.toNat + 2*y) 0

def main : IO Unit := do
  for r in [2,3,4,7] do
    for b in [0,1,15,16,17,80,81,82,255,256,257,2401,4095,4096,4097] do
      for j in [0,1,2] do
        let n := 2^b+j-1
        IO.println s!"height {r} {b} {j} {HeightCost.index r n}"
  for i in List.finRange (packets 2 2) do
    let x := init i
    let y := PathCost.Node.down toy x
    let z := run i
    IO.println s!"leaf {i.val} {y.addr.val} {z.addr.val} {pack (Keep.strip z.data)} {pack (List.ofFn (x.result toy))}"
  let f : Tag (Alphabet.period 1) := ⟨0,true⟩
  let b : Tag (Alphabet.period 1) := ⟨215,false⟩
  let a : Tag (Alphabet.period 1) := ⟨71,true⟩
  let L := Alphabet.seven 1 (by decide)
  for gap in [0,1,7] do
    for ss in [[],[[]],[[f]],[[f,b],[a]],[[b],[],[a,f]]] do
      let w := WordPrint.padded L gap ss
      let bits := (w.take (w.length-gap)).map fun v => if v then 'H' else 'P'
      IO.println s!"strands {gap} x{String.ofList bits}"
