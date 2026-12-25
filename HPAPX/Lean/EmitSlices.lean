import CubicHP.StackSliceBridge

/-! Genuine folds with two data sites adjacent to the same return site. -/
open CubicHP CubicHP.Machine CubicHP.Machine.Stack

private def route (a p q i : ℤ) : Site :=
  let b := a+2*p+2
  let c := b+2*q+1
  if i ≤ a then (-1,0,i-a)
  else if i ≤ a+p then (-1,i-a,0)
  else if i = a+p+1 then (0,p,0)
  else if i ≤ b then (1,b-i,0)
  else if i ≤ b+q then (1,0,i-b)
  else if i ≤ c then (0,0,c-i)
  else (0,c-i,0)

set_option maxHeartbeats 600000 in
private theorem unique {a p q i j : ℤ} (hp : 0 < p) (_hq : 0 < q)
    (h : route a p q i = route a p q j) : i = j := by
  simp only [route] at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

set_option maxHeartbeats 600000 in
private theorem unit {a p q i j : ℤ} (hp : 0 < p) (hq : 0 < q)
    (h : i+1 = j) : Adj (route a p q i) (route a p q j) := by
  simp only [route]
  split_ifs <;> first | omega | (simp [Adj,dirs]; omega)

private def turn (w : Word) (a p q : ℕ) : Fold w where
  pos i := route a (p+1 : ℕ) (q+1 : ℕ) i.val
  unique := by
    intro i j h
    have z := unique (p := (p+1 : ℕ)) (q := (q+1 : ℕ))
      (a := a) (i := i.val) (j := j.val) (by omega) (by omega) h
    exact Fin.ext (by omega)
  step i j h := unit (by omega) (by omega) (by omega)

private def graph (g : ℕ) : Graph g where
  ab e := (e.val,e.val)
  bc e := (e.val,e.val)
  ac e := (e.val,e.val)
  ab_inj := fun _ _ h => Fin.ext (congrArg Prod.fst h)
  ac_inj := fun _ _ h => Fin.ext (congrArg Prod.fst h)
  bc_inj := fun _ _ h => Fin.ext (congrArg Prod.fst h)

private def text (s : Tape) := String.ofList (s.map fun b => if b then '1' else '0')

private def tags (M : ℕ) (mode : Nat) (v : Vertex) : Name M 1 := fun i _ =>
  let id := match v with | .A k | .B k | .C k => k
  if mode == 0 then false else if mode == 1 then id%2 == 1 else i.val%2 == 1

private def packetRank {g M : ℕ} (p : Fin g × Fin M) := p.1.val*M+p.2.val

private def emit (g M mode : ℕ) (u v p : Fin g × Fin M) (straight : Bool) : IO Unit := do
  let G := graph g
  let z := tags M mode
  let a := (G.dataId z .AB u).val
  let b := (G.dataId z .BC v).val
  let c := (G.returnId z (by decide) p).val
  let f := if straight then line (G.word z) else turn (G.word z) a ((b-a-2)/2-1) ((c-b-1)/2-1)
  IO.println s!"G {g} {M} {mode} {packetRank u} {packetRank v} {packetRank p} {straight}"
  for x in packetList g M do
    let i := G.dataId z .AB x
    let j := G.dataId z .BC x
    let k := G.returnId z (by decide) x
    let mut hits := ""
    for q in (packetList g M).product (packetList g M) do
      hits := hits.push (if Slices.hit ⟨⟨g,G⟩,M,1,by decide,z⟩ f x q.1 q.2 then '1' else '0')
    let found := match G.extract z (by decide) f x with
      | none => "-"
      | some (l,r) => toString (packetRank l * (g*M) + packetRank r)
    IO.println s!"P {packetRank x} {i.val} {j.val} {k.val} {hits} {found}"
  for j in List.finRange M do
    IO.println s!"S {j.val} {text (Graphs.triangles (G.slice z (by decide) f j))}"
  IO.println s!"R {text (Graphs.triangles (G.recover z (by decide) f))}"


private def enumerations : IO Unit := do
  let l := (packetList 2 2).product (packetList 2 2)
  for n in [:65536] do
    let r := l.find? fun z : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => n.testBit (packetRank z.1 * 4 + packetRank z.2)
    let first := r.map fun z => packetRank z.1 * 4 + packetRank z.2
    IO.println s!"F {n} {first.getD 16}"
  for n in [:4096] do
    let f := fun i : Fin 4 =>
      Finset.univ.filter fun j : Fin 3 => n.testBit (3*i.val+j.val)
    IO.println s!"L {n} {text (marks (Slices.largest f (List.finRange 4)))}"

def main : IO Unit := do
  emit 1 1 0 (0,0) (0,0) (0,0) true
  emit 1 1 0 (0,0) (0,0) (0,0) false
  for mode in [:3] do
    for a in [:2] do
      for b in [:2] do
        for c in [:2] do
          emit 2 1 mode (Fin.ofNat 2 a,0) (Fin.ofNat 2 b,0) (Fin.ofNat 2 c,0) false
          emit 1 2 mode (0,Fin.ofNat 2 a) (0,Fin.ofNat 2 b) (0,Fin.ofNat 2 c) false
  enumerations
