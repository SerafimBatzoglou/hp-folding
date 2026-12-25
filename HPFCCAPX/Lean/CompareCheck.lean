import FccHP.CompareRound

/-! Input comparison at the actual tagged degree on a single-owner system. -/
open FccHP
open FccHP.Compare FccHP.Normalize FccHP.Mix FccHP.Power
abbrev A := Table.Bit

def source : Source Unit A 1 1 where
  graph := ⟨fun _ => (),fun _ => (),fun _ _ => 1⟩
  atInput _ := ()
  read _ x := x+1

def channel : Channel A := ⟨id,id,fun _ => rfl⟩

def parsePort (v : ℕ) : Tags :=
  let z := v / degree
  (z.testBit 3,z.testBit 2,z.testBit 1,z.testBit 0,Fin.ofNat _ v)

def portVal (e : Tags) : ℕ :=
  let (a,b,c,d,i) := e
  8*a.toNat+4*b.toNat+2*c.toNat+d.toNat+i.val%13

def advice (b : A) : Assignment A 1 1 4
  | .inl v => fun a p =>
    let score := (List.finRange a.val).foldl (fun r j => 5*r+portVal (p j)) (v.val+2)
    if score%7 < 3 then 1 else 0
  | .inr _ => Compare.tag channel 4 b

def main : IO Unit := do
  let lines ← (← IO.getStdin).readToEnd
  for line in lines.splitOn "\n" do
    if line.isEmpty then continue
    let [k,h,b,x,y,z] := (line.splitOn " ").map (fun s => s.toNat!) |
      throw (IO.userError "bad input")
    let arr := #[x,y,z]
    let p : Path Tags 8 := fun j => parsePort (arr[j.val]? |>.getD 0)
    let e : Side 1 1 4 := ((0,Fin.ofNat 2 k), Fin.ofNat _ h,p,0)
    let w := advice (if b = 0 then 0 else 1)
    let q := network source channel 4
    let target := (answer (motion source) (reserved e.1) e.2).1
    let result := opinion (motion source) (reports w) (reserved e.1) e.2
    let ok := decide (q.holds w (.inr e))
    let actual := (q.right (.inr e)).elim Fin.val (fun _ => 100)
    IO.println s!"{target} {actual} {result.val} {(raw channel w 0).val} {ok}"
