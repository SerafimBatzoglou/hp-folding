module

public import FccHP.IterateLayout

/-! Renumber the graph after each round. This returns to the same fixed type of designated system. -/
@[expose] public section
namespace FccHP.Iterate
open Expander Mix Power Normalize Compare
variable {V X Y I J A : Type} {m n N t : ℕ}

structure System (N : ℕ) where
  vars : ℕ
  tests : ℕ
  src : Source (Fin vars) Table.Symbol tests N

namespace System
abbrev Labeling (B : System N) := Fin B.vars → Table.Symbol

def read (B : System N) (f : B.Labeling) := bits B.src f

def accepts (B : System N) (f : B.Labeling) := ∀ i, B.src.graph.holds f i

def error (B : System N) (f : B.Labeling) := rate B.src.graph f

end System

variable (v : Number V) (i : Number I) (G : Table.Network V I Table.Symbol)
  (p : Fin N → V)

def indexed : System N where
  vars := v.size
  tests := i.size
  src := {
    graph := {
      left j := v.id (G.left (i.id.symm j))
      right j := v.id (G.right (i.id.symm j))
      test j := G.test (i.id.symm j) }
    atInput j := v.id (p j)
    read _ a := a 0 }

def put (a : V → Table.Symbol) : Fin v.size → Table.Symbol := a ∘ v.id.symm
def get (a : Fin v.size → Table.Symbol) : V → Table.Symbol := a ∘ v.id

theorem indexed_read (a : Fin v.size → Table.Symbol) :
    (indexed v i G p).read a = fun j => get v a (p j) 0 := rfl

theorem indexed_holds (a : Fin v.size → Table.Symbol) (k : I) :
    (indexed v i G p).src.graph.holds a (i.id k) ↔ G.holds (get v a) k := by
  simp [Table.Network.holds,indexed,get]

theorem indexed_yes (a : V → Table.Symbol) (h : ∀ j, G.holds a j) :
    (indexed v i G p).accepts (put v a) := by
  intro j
  obtain ⟨k,rfl⟩ := i.id.surjective j
  apply (indexed_holds v i G p (put v a) k).mpr
  have e : get v (put v a) = a := funext (fun x => congrArg a (v.id.symm_apply_apply x))
  rw [e]
  exact h _

theorem indexed_error [Fintype I] (a : Fin v.size → Table.Symbol) :
    (indexed v i G p).error a = rate G (get v a) := by
  unfold System.error
  erw [rate_formula (indexed v i G p).src.graph,rate_formula G,← avg_equiv i.id]
  apply congrArg avg
  funext k
  simp [Table.Network.holds,indexed,get]
  erw [ite_not]
  congr 1

end FccHP.Iterate
