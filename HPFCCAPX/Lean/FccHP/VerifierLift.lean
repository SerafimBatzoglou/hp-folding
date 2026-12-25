module

public import FccHP.VerifierRule

/-! Realize any satisfying assignment without changing the designated inputs. -/
@[expose] public section
namespace FccHP.Verifier
open Iterate Protect
variable {V I X Y : Type} {n t N : ℕ}

namespace Net
variable (G : Net V I N)

def lift (a : V → Bool) : V ⊕ Id I N → Table.Symbol
  | .inl x => fun _ => Iterate.flag.symm (a x)
  | .inr i => (booleans 4).symm (a ∘ (G.row i).name)

theorem edge (f : V ⊕ Id I N → Table.Symbol) (i : Id I N) (j : Fin 4) :
    G.graph.holds f (i,j) ↔
      f (.inl ((G.row i).name j)) 0 = f (.inr i) j ∧
      (G.row i).pass (booleans 4 (f (.inr i))) = true := by
  simp [Table.Network.holds,graph]

theorem lift_ok (a : V → Bool) (h : G.accepts a) :
    ∀ e, G.graph.holds (G.lift a) e := by
  rintro ⟨i,j⟩
  rw [G.edge]
  refine ⟨rfl,?_⟩
  rw [lift,Equiv.apply_symm_apply]
  cases i with
  | inl i => exact h i
  | inr _ => rfl

def decoded (f : G.system.Labeling) (x : V) :=
  Iterate.flag (Iterate.get G.verts f (.inl x) 0)

theorem designated (f : G.system.Labeling) :
    booleans N (G.system.read f) = G.reads (G.decoded f) := rfl

theorem complete (a : V → Bool) (h : G.accepts a) :
    ∃ f, booleans N (G.system.read f) = G.reads a ∧ G.system.accepts f := by
  refine ⟨Iterate.put G.verts (G.lift a),?_,indexed_yes _ _ _ _ _ (G.lift_ok a h)⟩
  refine (G.designated _).trans ?_
  have e : G.decoded (Iterate.put G.verts (G.lift a)) = a := by
    funext x
    simp [decoded,Iterate.get,Iterate.put,lift]
  rw [e]

end Net
end FccHP.Verifier
