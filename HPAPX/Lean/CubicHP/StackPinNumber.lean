module

public import CubicHP.StackPinSize

/-! Calculate every pin's stable number and the actual observed output slot, including zero ticks. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U R : Type} {k : U → R} {x : U → Tape} {n i t m : U → ℕ}
  {M : Computer} (E : Enumeration M)

theorem state (p : Rates) (q : ↥M.S) (base : Count k x m) :
    Count k x (fun u => number E (n := n u) p (m u) (.inl q)) :=
  (base.add (Count.const k x (ordinal E q * p.q))).pred

theorem address (p : Rates) (a : Count k x n) (base : Count k x m)
    (j : ∀ u, Cell (n u)) (b : Count k x (fun u => (j u).val)) (s : Symbol) :
    Count k x (fun u => number E p (m u) (.inr (j u,s))) :=
  ((base.add (earlier E p a b)).add ((Count.const k x (order s)).mul (cell p a b))).pred

theorem output (a : Count k x n) (time : Count k x t) (base : Count k x m)
    (j : ∀ u, Cell (n u)) (b : Count k x (fun u => (j u).val)) (s : Symbol) :
    Count k x (fun u => lastPin E (.inr (j u,s)) (t u) (m u)) := by
  have eq : Fast k x (fun u => [decide (t u = 0)]) := by
    apply (time.le (.const k x 0)).congr
    intro u
    simp
  exact select eq (address E Wires.Layout.first a base j b s)
    (address E (later E) a ((base.add (size E a time)).sub (layer E (later E) a)) j b s)

theorem observation {d : U → ℕ} (start : ∀ u, Fin (d u)) (input : ∀ u, Pattern (d u))
    (ρ : ∀ u, Fin (d u) → ℕ)
    (a : Count k x n) (time : Count k x t) (base : Count k x m)
    (j : ∀ u, Cell (n u)) (b : Count k x (fun u => (j u).val)) (s : Symbol) :
    let f := fun u => device E (start u) (input u) (.inr (j u,s)) (t u) (m u) (ρ u)
    Count k x (fun u => (f u).rows.length) ∧ Count k x (fun u => (f u).out) := by
  exact ⟨(size E a time).congr fun _ => (shape E _ _ _ _ _ _).1.symm,
    (output E a time base j b s).congr fun _ => (shape E _ _ _ _ _ _).2.symm⟩

end CubicHP.Machine.Stack.Pins
