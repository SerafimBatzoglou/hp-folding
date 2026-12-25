module

public import CubicHP.StackGameCells

/-! Tabulate the actual ternary long-code system given access to each pair of endpoints and its relation. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Games

open Amplify LongCode
variable {U R B : Type} {k : U → R} {x : U → Tape}
  {V I : U → Type} {v : ∀ u, Numbering (V u)} {i : ∀ u, Numbering (I u)}
  {G : ∀ u, Game (V u) (I u) B} {e : ∀ u, I u}

structure Available (k : U → R) (x : U → Tape) {V I : U → Type}
    (v : ∀ u, Numbering (V u)) (i : ∀ u, Numbering (I u))
    (G : ∀ u, Game (V u) (I u) B) : Prop where
  vertices : Count k x (fun u => (v u).n)
  edges : Count k x (fun u => (i u).n)
  read : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, I (f w)),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Count (fun w => k (f w)) z (atIndex (fun w => i (f w)) j) →
    Edge (fun w => k (f w)) z (fun w => v (f w)) (fun w => G (f w)) j

theorem cell_count (b : Numbering B)
    (n : Count k x (fun u => (v u).n)) (m : Count k x (fun u => (i u).n)) :
    Count k x (fun u => (Game.cells (v u) (i u) b).n) :=
  (n.mul (.const k x b.words.n)).add (m.mul (.const k x (b.pair b).words.n))

theorem Available.tests (h : Available k x v i G) (b : Numbering B) :
    Literals.Available k x (fun u => (G u).tests (v u) (i u) b) := by
  refine ⟨h.edges.mul (.const k x (Game.seeds b).n),
    cell_count (v := v) (i := i) b h.vertices h.edges,?_⟩
  intro W f z j src ix
  have a := (split (i := fun w => i (f w)) b j ix).1
  exact accesses (v := fun w => v (f w)) (i := fun w => i (f w)) b
    (Pins.count_from h.vertices src) j ix (h.read W f z _ src a)

theorem Available.compile [∀ u, Nonempty (I u)] (h : Available k x v i G)
    (b : Numbering B) :
    Supplies k x (fun u => (G u).compile (v u) (i u) b) :=
  (h.tests b).ternary fun u => (Game.rows (i u) b).positive

end CubicHP.Machine.Stack.Games
