import FccHP.NormalizeFraction

/-! Check individual port addresses at the real degree without building a list of ports. -/
open FccHP.Normalize FccHP.Power FccHP.Mix
abbrev V := Fin 4
abbrev A := Fin 3

def menu : Menu A := ⟨0,List.finRange 3,fun i => List.mem_finRange i⟩
def val (w x : ℕ) := (w >>> (2*x)) % 4
def source (m n w t : ℕ) : Source V A m n where
  atInput j := Fin.ofNat _ (val w (2*m+j.val))
  read j x := if t.testBit (9*m+3*j.val+x.val) then 1 else 0
  graph := {
    left i := Fin.ofNat _ (val w (2*i.val))
    right i := Fin.ofNat _ (val w (2*i.val+1))
    test i a := if t.testBit (9*i.val+3*a.1.val+a.2.val) then 1 else 0 }

def main : IO Unit := do
  let lines ← (← IO.getStdin).readToEnd
  for line in lines.splitOn "\n" do
    if line.isEmpty then continue
    let [m,n,w,t,a,x,d] := (line.splitOn " ").map (fun s => s.toNat!) |
      throw (IO.userError "bad test")
    if h : x < count m n ∧ d < degree then
      let S := source m n w t
      let u : Copy m n → A := fun j => Fin.ofNat _ (val a j.val)
      let r := Vector.ofFn (project S menu u)
      let j : Copy m n := ⟨x,h.1⟩
      let i : Fin degree := ⟨d,h.2⟩
      let e : High m n := (j,true,true,false,true,i)
      let g := comparePort (j,i)
      let b := (motion S e).1
      let y := motion S g
      let ok := decide ((graph S).holds u e)
      let eq := decide ((graph S).holds u g)
      let c := (edits (owner S) menu u).card
      let mis := (failed S u).card
      let old := (S.graph.bad r.get).card
      let change := (Finset.univ.filter fun k =>
        repeatBits m (bits S r.get) k ≠ seen S u k).card
      let labels := String.intercalate " " ((List.finRange 4).map fun v => toString (r.get v))
      IO.println s!"{labels} {owner S j} {b} {ok} {y.1} {y.2.2.2.2.2} {eq} {c} {mis} {old} {change}"
    else throw (IO.userError "out of range")
