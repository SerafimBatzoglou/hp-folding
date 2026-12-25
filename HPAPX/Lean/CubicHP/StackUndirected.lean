module

public import CubicHP.StackPadRelation

/-! Both directions of the padded permutation, with reversed socket orientation and swapped relation arguments. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Sockets

open Amplify Normalize
variable {U R A B : Type} {k : U → R} {x : U → Tape}
    {n : U → ℕ} {D : ∀ u, Directed (Fin (n u)) A B}

theorem orient (a : Numbering A)
    (forward : ∀ e, Count k x (address a n e) →
      Count k x (address a n (fun u => (D u).move (e u))))
    (rev : ∀ e, Count k x (address a n e) →
      Count k x (address a n (fun u => (D u).move.symm (e u))))
    (rel : ∀ e, Count k x (address a n e) → Selects k x (fun u => (D u).rel (e u))) :
    Walks.Ports k x (fun u => Numbering.fin (n u)) (fun u => (D u).undirected) := by
  have addr (r : ∀ u, Fin (n u)) (j : Count k x (fun u => (r u).val)) (b : A) :
      Count k x (address a n (fun u => (r u,b))) :=
    pack a j (Selects.const k x b)
  constructor
  · rintro r j ⟨dir,b⟩
    cases dir
    · exact (split a (rev _ (addr r j b))).1
    · exact (split a (forward _ (addr r j b))).1
  · rintro r j ⟨dir,b⟩
    cases dir
    · exact (split a (rev _ (addr r j b))).2.map (Prod.mk true)
    · exact (split a (forward _ (addr r j b))).2.map (Prod.mk false)
  · rintro r j ⟨dir,b⟩
    cases dir
    · exact (rel _ (rev _ (addr r j b))).map (fun w (t : B × B) => w t.swap)
    · exact rel _ (addr r j b)

open Positions
variable {p : U → Problem} (b : ∀ u, (p u).rows ≤ n u)

theorem directions (h : Supplies k x p) (len : Count k x n) :
    Walks.Ports k x (fun u => Numbering.fin (n u))
      (fun u => (graph (p u) (b u)).undirected) :=
  orient (D := fun u => graph (p u) (b u)) (sockets ports)
    (fun e => move b (e := e) h) (fun e => reverse b (e := e) h len)
    (fun e => relation b (e := e) h)

end CubicHP.Machine.Stack.Sockets
