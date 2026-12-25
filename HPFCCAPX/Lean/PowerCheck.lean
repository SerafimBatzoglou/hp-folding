import FccHP.PowerAmplify

/-! Check the computed plurality, query endpoints, predicate and
counted contribution on explicit walks and arbitrary report arrays. -/
open FccHP FccHP.Power

abbrev V := Fin 4
abbrev I := Fin 3
abbrev L := Fin 3

def perm : Equiv.Perm (V × I) :=
  (((Equiv.swap (0,0) (1,1)).trans (Equiv.swap (0,1) (1,2))).trans
    ((Equiv.swap (1,0) (2,2)).trans (Equiv.swap (2,1) (3,0)))).trans
    (Equiv.swap (3,1) (3,2))

def order : Menu L := ⟨0,List.finRange 3,fun i => List.mem_finRange i⟩

def number {n : ℕ} (p : Mix.Path I n) : ℕ :=
  (List.finRange n).foldl (fun a i => a*3 + (p i).val) 0

def reports (w : ℕ) (x : V) : Report I L 3 := fun a p =>
  let index := 13*x.val + (3^a.val-1)/2 + number p
  Fin.ofNat _ ((w >>> (2*index)) % 4)

def relation (m : ℕ) : Rule V I L := fun e pair =>
  if m.testBit (9*(3*e.1.val+e.2.val) + 3*pair.1.val + pair.2.val) then 1 else 0

def main : IO Unit := do
  let lines ← (← IO.getStdin).readToEnd
  for line in lines.splitOn "\n" do
    if line.isEmpty then continue
    let [w,m,x,h,k] := (line.splitOn " ").map (fun s => s.toNat!) |
      throw (IO.userError "bad test")
    let z : Sample V I 3 := ((Fin.ofNat _ x, fun i => Fin.ofNat _ (k/3^(5-i.val))),Fin.ofNat _ h)
    let r := reports w
    let C := relation m
    let data := Vector.ofFn (decode perm r order)
    let f := data.get
    let u := violates perm C f
    let y := score perm r f u z
    let a := refused perm r C z
    let dst := (powered perm C 3).right z
    let b := Mix.hits perm (Mix.mark u) 6 z.1.1 z.1.2
    IO.println s!"{f 0} {f 1} {f 2} {f 3} {dst} {a} {y.num} {y.den} {b.num} {b.den}"
