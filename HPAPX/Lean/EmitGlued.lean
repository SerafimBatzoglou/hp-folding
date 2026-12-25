import CubicHP.StackGraphRecovery

/-! Binary graphs for two choices of owner, exact selections, and complete small triangle masks. -/
open CubicHP CubicHP.Machine CubicHP.Machine.Stack CubicHP.Patch

private def text (s : Tape) := String.ofList (s.map fun b => if b then '1' else '0')

private def matrix (n r : ℕ) : System (n*(r+1)) n := fun t h =>
  let z := finProdFinEquiv.symm t
  if z.2.val = 0 ∨ z.2.val = r then z.1
  else ⟨(z.1.val+h.val*z.2.val)%n,Nat.mod_lt _ z.1.pos⟩

private def owner (n r : ℕ) (last : Bool) : Covered (matrix n r) where
  owner _ x := finProdFinEquiv (x,if last then Fin.last r else 0)
  covers h x := by cases last <;> simp [matrix]

/- The interpreter is slow on deeply nested vector constructors.
   Check the array substitutions here before running the fixtures. -/
private def aab (i : Fin 33) : Fin 12 × Fin 12 :=
  (#[(0,7),(0,1),(1,0),(6,0),(7,2),(8,1),
    (1,1),(1,9),(2,6),(3,2),(8,2),(2,9),
    (2,3),(3,11),(4,8),(9,4),(10,3),(3,3),
    (4,11),(4,5),(5,4),(10,4),(6,5),(5,5),
    (5,7),(0,10),(11,0),(6,6),(7,7),(8,8),
    (9,9),(10,10),(11,11)] : Array (Fin 12 × Fin 12))[i.val]'(by exact i.isLt)
private theorem aab_eq : aab = ab :=
  funext (by decide)

private def abc (i : Fin 33) : Fin 12 × Fin 12 :=
  (#[(7,0),(1,10),(0,10),(0,1),(2,0),(1,0),
    (1,9),(9,1),(6,1),(2,6),(2,2),(9,3),
    (3,6),(11,2),(8,2),(4,3),(3,3),(3,11),
    (11,4),(5,8),(4,8),(4,5),(5,4),(5,7),
    (7,5),(10,5),(0,4),(6,6),(7,7),(8,8),
    (9,9),(10,10),(11,11)] : Array (Fin 12 × Fin 12))[i.val]'(by exact i.isLt)
private theorem abc_eq : abc = bc :=
  funext (by decide)

private def aac (i : Fin 33) : Fin 12 × Fin 12 :=
  (#[(0,0),(0,10),(1,10),(6,1),(7,0),(8,0),
    (1,9),(1,1),(2,1),(3,6),(8,2),(2,3),
    (2,6),(3,2),(4,2),(9,3),(10,3),(3,11),
    (4,4),(4,8),(5,8),(10,5),(6,4),(5,7),
    (5,5),(0,5),(11,4),(6,7),(7,6),(8,9),
    (9,8),(10,11),(11,10)] : Array (Fin 12 × Fin 12))[i.val]'(by exact i.isLt)
private theorem aac_eq : aac = ac :=
  funext (by decide)

private def avab (i : Fin 33) : Fin 33 :=
  (#[1,25,6,27,28,10,
    7,2,11,17,29,12,
    8,9,18,30,21,13,
    19,14,23,31,3,24,
    20,0,32,22,4,5,
    15,16,26] : Array (Fin 33))[i.val]'(by exact i.isLt)
private theorem avab_eq : avab = vab :=
  funext (by decide)

private def avbc (i : Fin 33) : Fin 33 :=
  (#[5,31,1,8,0,4,
    30,3,7,12,14,16,
    27,10,13,11,15,32,
    22,29,19,25,26,28,
    21,24,18,23,9,6,
    20,17,2] : Array (Fin 33))[i.val]'(by exact i.isLt)
private theorem avbc_eq : avbc = vbc :=
  funext (by decide)

variable {p n : ℕ}

private def localGraph {S : System p n} (C : Covered S) : Graph (count p n 27) where
  ab := Patch.pair C aab
  bc := Patch.pair C abc
  ac := Patch.pair C aac
  ab_inj := simple C (aab_eq.symm ▸ legal_ab)
  bc_inj := simple C (abc_eq.symm ▸ legal_bc)
  ac_inj := simple C (aac_eq.symm ▸ legal_ac)

private def generate (d : Triples.Data) (c : Covered d.atRow) :=
  Graphs.encode ⟨_,localGraph c⟩

example (d : Triples.Data) (c : Covered d.atRow) :
    generate d c = Graphs.encode (Graphs.make d c) := by
  have h : localGraph c = graph c := by
    unfold localGraph graph
    simp only [aab_eq,abc_eq,aac_eq]
  rw [generate,h]
  rfl

private def localV (S : System p n) (t : Fin p) (j : Fin 33) := face S t j (avab j) (avbc j)
private theorem localV_eq (S : System p n) : localV S = V S := by
  funext t j
  rw [localV,avab_eq,avbc_eq]
  rfl

private def decodeLocal (S : System p n) (a : Pack p n) :=
  marks (Finset.univ.filter fun t => ∀ j, localV S t j ∈ a)
example (S : System p n) (a : Pack p n) :
    decodeLocal S a = Patches.answerBits ⟨⟨p,n,S⟩,a⟩ := by
  simp only [decodeLocal,localV_eq]
  rfl

private def mixed (S : System p n) (s : Finset (Fin p)) : Pack p n :=
  Finset.univ.biUnion fun t =>
    if t ∈ s then Finset.univ.image (localV S t)
    else (Finset.univ.filter (fun i : Fin 33 => i.val < 27)).image (U S t)
example (S : System p n) (s : Finset (Fin p)) : mixed S s = paint S s := by
  simp only [mixed,localV_eq]
  rfl

private def emit (n r : ℕ) : IO Unit := do
  let d : Triples.Data := ⟨_,_,matrix n r⟩
  IO.println s!"M {n} {r} {text (Triples.encode d)}"
  for b in [false,true] do
    IO.println s!"G {b} {text (generate d (owner n r b))}"
  let S := matrix n r
  for t in List.finRange (n*(r+1)) do
    let a := Finset.univ.image (localV S t)
    let row := (List.finRange 33).map fun j =>
      let p := localV S t j
      s!"{p.1.val} {p.2.1.val} {p.2.2.val}"
    IO.println s!"V {t.val} {String.intercalate " " row}"
    let hit := decodeLocal S a
    let misses := (List.finRange 33).map fun j =>
      text (decodeLocal S (a.erase (localV S t j)))
    IO.println s!"D {t.val} {text hit} {String.intercalate " " misses}"
  for z in [:4] do
    let chosen := Finset.univ.filter (fun t : Fin (n*(r+1)) => (t.val+z)%4 < z)
    let a := mixed S chosen
    if 0 < n then IO.println s!"S {z} {text (decodeLocal S a)}"

private def masks {p n : ℕ} (S : System p n) (t : Fin p) : IO Unit := do
  let allV := Finset.univ.image (localV S t)
  let start := localV S t 0
  let tests : List (Pack p n) :=
    [∅,allV,allV.erase start,insert (U S t 0) allV,{face S t 2 1 3,face S t 3 1 2}]
  for a in tests do
    IO.println s!"B {text (Graphs.triangles a)} {text (decodeLocal S a)}"

def main : IO Unit := do
  for p in [(0,0),(1,0),(1,5),(2,2),(3,3),(4,2),(5,1)] do
    emit p.1 p.2
  masks (matrix 1 0) 0
