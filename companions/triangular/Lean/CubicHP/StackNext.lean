module

public import CubicHP.StackTransitions

/-! Uniform emission of every state and symbol expression of a transition layer. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U V R : Type} {k : U → R} {x : U → Tape}

open Wires
variable {M : Computer} (E : Enumeration M) (p : Rates) {n m : U → ℕ}
  (a : Count k x n) (b : Count k x m)
include a b

theorem transition {w : ∀ u, Pin M (n u)}
    (h : ∀ key, Built k x (source E p n m) (fun u => Sim.output M key (w u))) :
    Built k x (source E p n m) (fun u => E.next (w u)) := by
  unfold Enumeration.next
  apply Built.any
  · exact anchor_number E p a b
  · intro key
    exact (enabled_gate E p a b key).both (h key)

theorem next_state (q : ↥M.S) :
    Built k x (source E p n m) (fun _ => E.next (.inl q)) :=
  transition E p a b (fun key => out_state E p a b key q)

theorem next_cell (j : ∀ u, Cell (n u)) (i : Count k x (fun u => (j u).val)) (s : Symbol) :
    Built k x (source E p n m) (fun u => E.next (.inr (j u,s))) :=
  transition E p a b (fun key => out_cell E p a b key j i s)

end CubicHP.Machine.Stack.Pins
