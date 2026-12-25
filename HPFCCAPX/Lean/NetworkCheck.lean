import FccHP.TableSize

/-! Read arbitrary tables in a two-vertex graph with a pinned bit, a
loop and two parallel edges. Check all four transformed constraints. -/
open FccHP.Table

abbrev L := Fin 2
abbrev E := Fin 3
def getBit (n i : ℕ) : Bit := if n.testBit i then 1 else 0
def vector2 (n : ℕ) : L → Bit := fun i => getBit n i.val
def vector4 (n : ℕ) : L × L → Bit := fun i => getBit n (i.1.val*2+i.2.val)

def exampleGraph (r : ℕ) : Network L E L where
  left _ := 0
  right i := if i = 0 then 0 else 1
  test i := vector4 (r >>> (4*i.val))

def pins : Pins L L := fun i =>
  if i = 0 then some (fun b => if b = 0 then 1 else 0) else none

def addr : Slot L E L → ℕ
  | .inl (v,x) => v.val*4 + (x 0).val + 2*(x 1).val
  | .inr (i,x) => 8 + 16*i.val + (x (0,0)).val + 2*(x (0,1)).val +
    4*(x (1,0)).val + 8*(x (1,1)).val

def assignment (w t : ℕ) : Network.Out L E L → Symbol
  | .inl u => fun j => if j = 0 then getBit w (addr u) else 1
  | .inr _ => fun j => getBit t j.val

def main : IO Unit := do
  let lines ← (← IO.getStdin).readToEnd
  for line in lines.splitOn "\n" do
    if line.isEmpty then continue
    let [w,t,r,e,i,j,a,b,c,d,f,g,x,y,z] := (line.splitOn " ").map (fun s => s.toNat!) |
      throw (IO.userError "bad test")
    let k : Check E L :=
      (Fin.ofNat _ e,Fin.ofNat _ i,Fin.ofNat _ j,(vector2 a,vector2 b,vector2 c),
        (vector2 d,vector2 f,vector2 g),vector4 x,vector4 y,vector4 z)
    let G := exampleGraph r
    let q := G.issue pins k
    let u := assignment w t
    let labels := Network.backward pins 0 u
    let names := (List.finRange 4).map fun m => toString (addr (q.atBit m))
    let edges := (List.finRange 4).map fun m => toString (decide ((G.reduce pins).holds u (k,m)))
    let passed := q.check (Tuple.bit u ∘ q.atBit)
    let ok := decide (G.holds labels k.1)
    let raw := (Network.visibleBits u 0).val
    IO.println (String.intercalate " " (names ++ edges ++
      [toString passed,toString (labels 0),toString (labels 1),toString raw,toString ok]))
