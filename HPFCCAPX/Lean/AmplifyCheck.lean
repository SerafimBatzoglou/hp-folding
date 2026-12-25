import FccHP.LimitAmplify

/-! Small instances of the exact motion combinator and report-word recursion,
together with binary table accumulation and capped iteration. -/
open FccHP
open FccHP.Format (Data)

abbrev Tag := Mix.Ports (Fin 3)
def rot (i : Fin 5) (d : Fin 3) : Rotation.Map 5 3 :=
  (Equiv.addRight i).prodCongr (Equiv.addRight d)

def perm := Mix.regular (rot 1 1) (rot 2 2) (rot 3 1)
def tag (i : ℕ) : Tag := (i.testBit 3,i.testBit 2,i.testBit 1,i.testBit 0,Fin.ofNat 3 (i/16))
def index (x : Tag) :=
  8*x.1.toNat + 4*x.2.1.toNat + 2*x.2.2.1.toNat + x.2.2.2.1.toNat + 16*x.2.2.2.2.val

def bits (w : Data) := "b" ++ String.ofList (w.map (fun x => if x then '1' else '0'))

def main : IO Unit := do
  for m in [0,1,2,4,5] do
    for n in [0,1,2,3,6] do
      for j in List.finRange (Normalize.count m n) do
        let k := Normalize.swap m n j
        IO.println s!"swap {m} {n} {j.val} {k.val} {Motion.adjacent m j.val}"
  for i in [0:48] do
    for x in List.finRange 5 do
      let y := perm (x,tag i)
      IO.println s!"edge {x.val} {i} {y.1.val} {index y.2}"
    for n in [0,1,2,5,10] do
      let w := fun j : Fin n => tag ((i + 13*j.val + j.val*j.val)%48)
      let z := Power.trip perm n (Fin.ofNat 5 i,w)
      let log := (List.ofFn (index ∘ z.2)).foldl (fun a j => 48*a+j) 0
      IO.println s!"trip {i} {n} {z.1.val} {log}"
  let inputs : List Data := [[],[true],[false,false],[false,true,false],[true,true,false,true]]
  for a in inputs do
    for n in [0,1,2,4,7] do
      let f := fun x : Data => x.reverse ++ [false]
      IO.println s!"rows {bits a} {n} {bits (Batch.state f a n)}"
      for cap in [0,1,2,3,5,11,23] do
        let x : Limit.Task := ⟨n,cap,a⟩
        IO.println s!"cap {bits a} {n} {cap} {bits (Limit.run (fun l => true :: (l ++ l)) x n)}"
