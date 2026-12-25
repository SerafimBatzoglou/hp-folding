import CubicHP

/-! Small mixed-alphabet tests, a formula with five differently sized
    occurrence sets, and all patterns for a five-bit candidate. -/
open CubicHP CubicHP.Clause CubicHP.Alphabet CubicHP.Expansion

private def value (a : Symbol 2) : ℕ := a.elim Fin.val (fun i => 2+i.val)

private def demo : Queries 2 2 2 3 2 where
  address j := if j = 0 then ![.inl 0,.inr 1,.inr 0] else ![.inr 0,.inl 1,.inr 0]
  accepts j x := decide ((value (x 0) + 2*value (x 1) + 3*value (x 2)) % 3 = j.val)

private def clauseSet : Formula 4 5 :=
  ⟨fun i => ![0,1,0,2,1,3,0,2,1,0,1,0] (Edges.index i), fun _ => 0⟩

private def steps : Steps 4 := fun n p =>
  ⟨(p.1.val + p.2.val + 1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt p.1.isLt)⟩

private def digits (n mask : ℕ) : Assignment n :=
  fun i => if mask.testBit i.val then 1 else 0

def main : IO Unit := do
  let T := binary demo
  for m in List.range 256 do
    let b := digits 8 m
    let result := (List.finRange 2).map fun i => toString (T.accepts i (Constraint.read T b i))
    IO.println s!"test {m} {String.intercalate " " result}"
  let E := globalEdges steps clauseSet
  for j in List.finRange 48 do
    IO.println s!"edge {j.val} {(Edges.index (E.src j)).val} {(Edges.index (E.dst j)).val}"
  for m in List.range 2048 do
    let x := BinarySource.extract 5 (digits 11 m)
    IO.println s!"word {m} w{String.join (x.map (fun i => toString i.val))}"
