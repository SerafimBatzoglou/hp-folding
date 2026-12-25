import FccHP.MixEstimate

/-! A small reversible graph with known global walk. Compare rotations
and traversal counts on arbitrary directed markings and paths. -/
open FccHP.Mix

abbrev V := Fin 3
abbrev Port := Ports V

def rot : Equiv.Perm (V × Port) :=
  let g : Equiv.Perm (V × V) := Equiv.prodComm _ _
  let p : Equiv.Perm (V × V) := (Equiv.swap (0,1) (2,0)).trans (Equiv.swap (2,0) (1,2))
  let q : Equiv.Perm (V × V) := Equiv.swap (0,0) (2,2)
  regular g p q

def port (i : ℕ) : Port :=
  let b := i/3
  (b.testBit 3,b.testBit 2,b.testBit 1,b.testBit 0,Fin.ofNat _ i)

def number (i : Port) : ℕ :=
  let (a,b,c,d,x) := i
  3*(a.toNat*8+b.toNat*4+c.toNat*2+d.toNat) + x.val

def indicator (h : ℕ) (e : V × Port) := h.testBit (48*e.1.val + number e.2)

def main : IO Unit := do
  let lines ← (← IO.getStdin).readToEnd
  for line in lines.splitOn "\n" do
    if line.isEmpty then continue
    let h::v::a::xs := (line.splitOn " ").map (fun s => s.toNat!) |
      throw (IO.userError "bad test")
    let src : V := Fin.ofNat _ v
    let dst := rot (src,port a)
    let arr := xs.toArray
    let path : Path Port arr.size := fun j => port arr[j]
    let m := hits rot (mark (indicator h)) arr.size src path
    IO.println s!"{dst.1} {number dst.2} {m.num} {m.den}"
