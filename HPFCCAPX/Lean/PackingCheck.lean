import FccHP.StreamGeometry

/-! Feed proposals directly to the graph portion of the decoder.
Each of the three arrays lists the four edges of a complete 2 by 2 graph. -/
open FccHP FccHP.Seven

private def edge (i : Fin 4) := (i.val / 2,i.val % 2)
private def graph : Tripartite ℕ 4 := ⟨edge,edge,edge⟩

private def makePair (i : Inner 4 3) (kind : ℕ) : Option (Side 4 3 × Side 4 3) :=
  let a := i.1.val / 2
  let b := kind % 2
  let c := i.1.val % 2
  let left : Fin 8 := ⟨(2*a+b)%8,by omega⟩
  let right : Fin 8 := ⟨(4+2*b+c)%8,by omega⟩
  let other : Fin 3 := ⟨(i.2.val+1)%3,by omega⟩
  match kind with
  | 0 | 1 => some ((left,i.2),(right,i.2))
  | 2 => none
  | 3 => some ((left,other),(right,i.2))
  | 4 => some ((left,i.2),(right,other))
  | 5 => some ((right,i.2),(left,i.2))
  | 6 => some ((left,i.2),(⟨(right.val+2)%4+4,by omega⟩,i.2))
  | 7 => some ((⟨(left.val+2)%4,by omega⟩,i.2),(right,i.2))
  | _ => some ((left,i.2),(⟨(right.val+1)%4+4,by omega⟩,i.2))

private def render (s : Selection 4) : String :=
  let one := fun i => match s i with
    | none => "-"
    | some (l,r) => toString (4*l.val+r.val)
  String.intercalate "," ((List.finRange 4).map one)

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let v := (line.trimAscii.toString.splitOn " ").map String.toNat!
    if v.length != 12 then throw (IO.userError "expected 12 proposals")
    let c := fun i : Inner 4 3 => makePair i v[4*i.2.val+i.1.val]!
    let tables := (List.finRange 3).map (fun t => render (graph.phase c t))
    IO.println (String.intercalate " " (tables ++ [render (graph.best c)]))
