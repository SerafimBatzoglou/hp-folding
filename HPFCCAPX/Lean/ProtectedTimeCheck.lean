import FccHP.CompareCostFamily

/-! Exercise the concrete definitions, including a repeated operand, an extra
validity bit, zero objective width and shifts near powers of two. -/
open FccHP Verifier

def sample (m v : ℕ) (d : Threshold.Mode) : Format.Input :=
  let valid : Wire (m+1) 1 := .inl (Fin.last m)
  let C : Circuit (m+1) 1 :=
    ⟨fun _ => valid,fun _ => valid,fun _ x y => x && y,.inr 0,fun _ => trivial,fun _ => trivial⟩
  ⟨m+1,1,m,d,C,(fun i => .inl i.castSucc),fun i => decide (i.val = m) || v.testBit i.val⟩

def bits (w : Format.Data) := String.ofList (w.map (fun x => if x then '1' else '0'))

def main : IO Unit := do
  for t in [0,1,2,3,4,5,8,9,15,16,17,31,32,33,64,65,127,128,129] do
    let p := Protect.prime t
    IO.println s!"field {t} {p} {Protect.width t} {Protect.length t}"
    if t ≤ 5 then
      for x in List.finRange (Protect.prime t) do
        for i in List.finRange t do
          IO.println s!"step {t} {x.val} {i.val} {(increment x i).val}"
        for j in List.finRange (Protect.length t) do
          let u := encodeAt t j (Protect.order _ x)
          IO.println s!"mask {t} {x.val} {j.val} {(sampleAt t j).val} {u.toNat}"
  for m in [0,1,2,3,4,5,6,7,8,9,17,64,129] do
    for v in (if m ≤ 6 then List.range (2^m) else [0,1,2^(m-1)-1,2^(m-1),2^m-1,2^m/3]) do
      for (a,b,c) in [(1,1,0),(3,2,1),(2,3,0),(101,97,96),(7^9,5^9,5^9-1)] do
        let dig := v.testBit
        for k in [0:m+1] do
          let r := Scale.carry a c dig k
          let z := Scale.upper b dig m (m-k)
          let u := (r+a*z)%(b*2)/b
          IO.println s!"digit {m} {v} {a} {b} {c} {k} {r} {z} {u}"
      if m ≤ 6 then
        for mode in [true,false] do
          let d := if mode then Threshold.Mode.maximize else .minimize
          let x := sample m v d
          for i in [0,1,3,8] do
            let C := CompareCost.query (3/2) i x
            IO.println s!"query {m} {v} {mode.toNat} {i} {bits (GateTape.packet C)}"
