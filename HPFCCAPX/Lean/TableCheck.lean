import FccHP.TableCount

/-! Emit all four query addresses and the outcome. The Python driver
generates tables, relations and masks independently. -/
open FccHP.Table

abbrev L := Fin 2
def bitAt (n i : ℕ) : Bit := if n.testBit i then 1 else 0
def mask (n : ℕ) : L → Bit := fun i => bitAt n i.val
def pairMask (n : ℕ) : L × L → Bit := fun i => bitAt n (i.1.val*2+i.2.val)
def pack (x : L → Bit) := (x 0).val + 2*(x 1).val
def pairPack (x : L × L → Bit) :=
  (x (0,0)).val + 2*(x (0,1)).val + 4*(x (1,0)).val + 8*(x (1,1)).val

def loc : Locations L L ℕ where
  left := pack
  right x := 4 + pack x
  aux x := 8 + pairPack x

def main : IO Unit := do
  let lines ← (← IO.getStdin).readToEnd
  for line in lines.splitOn "\n" do
    if line.isEmpty then continue
    let [w,r,i,j,a,b,c,d,e,f,x,y,z] := (line.splitOn " ").map (fun s => s.toNat!) |
      throw (IO.userError "bad test")
    let k : Schedule L L :=
      (Fin.ofNat _ i,Fin.ofNat _ j,(mask a,mask b,mask c),(mask d,mask e,mask f),
        pairMask x,pairMask y,pairMask z)
    let q := loc.query (pairMask r) k
    let ok := q.check (bitAt w ∘ q.atBit)
    let h := decode 0 (bitAt w ∘ loc.left)
    let t := decode 0 (bitAt w ∘ loc.right)
    IO.println s!"{q.atBit 0} {q.atBit 1} {q.atBit 2} {q.atBit 3} {ok} {h} {t}"
