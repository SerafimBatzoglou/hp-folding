module

public import FccHP.OrbitRepeat
public import FccHP.MaterializeTable

/-! An explicit binary description for a materialized system with a variable number of designated readings. -/
@[expose] public section
namespace FccHP.GraphTape
open Iterate Materialize NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ}

abbrev Body (N v m : ℕ) :=
  (Fin m → Fin v) × (Fin m → Fin v) × (Fin m → Fin Materialize.pairs.size → Table.Bit) ×
  (Fin N → Fin v) × (Fin N → Fin Number.symbol.size → Table.Bit)

def bit : Format.Field Table.Bit := Format.bit.equiv Iterate.flag

def body (N v m : ℕ) : Format.Field (Body N v m) :=
  (rows (finite v) m).prod ((rows (finite v) m).prod
    ((rows (rows bit Materialize.pairs.size) m).prod ((rows (finite v) N).prod
      (rows (rows bit Number.symbol.size) N))))

def fields (B : System N) : Body N B.vars B.tests :=
  (B.src.graph.left,B.src.graph.right,fun i => B.src.graph.test i ∘ Materialize.pairs.id.symm,
    B.src.atInput,fun j => B.src.read j ∘ Number.symbol.id.symm)

def restore (b : Body N v m) : System N where
  vars := v
  tests := m
  src := {
    graph := {
      left := b.1
      right := b.2.1
      test i := b.2.2.1 i ∘ Materialize.pairs.id }
    atInput := b.2.2.2.1
    read j := b.2.2.2.2 j ∘ Number.symbol.id }

theorem restored (B : System N) : restore (fields B) = B := by
  simp only [restore,fields,tabulate_eq]

def encode (B : System N) :=
  unary.write N ++ (unary.write B.vars ++
    (unary.write B.tests ++ (body N B.vars B.tests).write (fields B)))

abbrev Graph := (n : ℕ) × System n

def read (a : Data) : Option (Graph × Data) := do
  let (n,r) ← unary.read a
  let (v,r) ← unary.read r
  let (m,r) ← unary.read r
  let (b,r) ← (body n v m).read r
  return (⟨n,restore b⟩,r)

theorem round (B : System N) (a : Data) : read (encode B ++ a) = some (⟨N,B⟩,a) := by
  simp only [encode,List.append_assoc,read,unary.law,Option.bind_eq_bind,Option.bind_some,
    Format.Field.law,restored]
  rfl
end FccHP.GraphTape
