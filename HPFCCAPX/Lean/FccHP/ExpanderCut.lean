module

public import FccHP.TorusNumber

/-! Directed regular multigraphs as permutations of labeled ports.
The cut counts all disagreements, in both orientations. -/
@[expose] public section
namespace FccHP.Expander

variable {X I : Type} [Fintype X] [Fintype I]

def color (u : X → Bool) (b : Bool) := Finset.univ.filter (fun x => u x = b)

def boundary (P : Equiv.Perm (X × I)) (u : X → Bool) :=
  Finset.univ.filter (fun x => u x.1 ≠ u (P x).1)

def Cuts (P : Equiv.Perm (X × I)) :=
  ∀ u, min (color u false).card (color u true).card ≤ (boundary P u).card

end FccHP.Expander
