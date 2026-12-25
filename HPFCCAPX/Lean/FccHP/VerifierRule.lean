module

public import FccHP.IterateFamily

/-! Four-place Boolean predicates. Names can coincide. Each predicate has a private copy of its input tuple. -/
@[expose] public section
namespace FccHP.Verifier
open Iterate Protect
variable {V I X Y : Type} {n t N : ℕ}

structure Rule (V : Type) where
  name : Fin 4 → V
  pass : Bits 4 → Bool

namespace Rule

def Holds (r : Rule V) (a : V → Bool) := r.pass (a ∘ r.name) = true

def map (r : Rule V) (f : V → X) : Rule X := ⟨f ∘ r.name,r.pass⟩

theorem mapped (r : Rule V) (f : V → X) (a : X → Bool) :
    (r.map f).Holds a ↔ r.Holds (a ∘ f) := Iff.rfl

def one (x : V) (p : Bool → Bool) : Rule V := ⟨fun _ => x,fun a => p (a 0)⟩

def two (x y : V) (p : Bool → Bool → Bool) : Rule V :=
  ⟨![x,y,y,y],fun a => p (a 0) (a 1)⟩

def four (x y z w : V) (p : Bool → Bool → Bool → Bool → Bool) : Rule V :=
  ⟨![x,y,z,w],fun a => p (a 0) (a 1) (a 2) (a 3)⟩

end Rule

structure Net (V I : Type) (N : ℕ) where
  wires : Number V
  rows : Number I
  entry : Fin N → V
  rule : I → Rule V

namespace Net
variable (G : Net V I N)

def reads (a : V → Bool) : Bits N := a ∘ G.entry
def accepts (a : V → Bool) := ∀ i, (G.rule i).Holds a

abbrev Id (I : Type) (N : ℕ) := I ⊕ Fin N

def row : Id I N → Rule V
  | .inl i => G.rule i
  | .inr j => Rule.one (G.entry j) (fun _ => true)

def verts := G.wires.sum (G.rows.sum (Number.fin N))
def edges := (G.rows.sum (Number.fin N)).prod (Number.fin 4)

def graph : Table.Network (V ⊕ Id I N) (Id I N × Fin 4) Table.Symbol where
  left e := .inl ((G.row e.1).name e.2)
  right e := .inr e.1
  test e p :=
    if p.1 0 = p.2 e.2 ∧ (G.row e.1).pass (booleans 4 p.2) = true then 1 else 0

def system := Iterate.indexed G.verts G.edges G.graph (Sum.inl ∘ G.entry)

theorem size : G.system.size = G.wires.size + (G.rows.size+N) + (G.rows.size+N)*4 := rfl
theorem enough : N ≤ G.system.tests := by
  change N ≤ (G.rows.size+N)*4
  omega

end Net
end FccHP.Verifier
