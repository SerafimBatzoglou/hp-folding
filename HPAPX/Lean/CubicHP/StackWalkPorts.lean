module

public import CubicHP.StackGameLabels

/-! Fixed-length walks, including the exact sequence of incoming ports for the return trip. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Walks

open Amplify PortWalk LongCode
variable {U R A B : Type} {k : U → R} {x : U → Tape}
  {V : U → Type} {v : ∀ u, Numbering (V u)}
  {S : ∀ u, System (V u) A B} {p : ∀ u, V u}

structure Ports (k : U → R) (x : U → Tape) {V : U → Type}
    (v : ∀ u, Numbering (V u)) (S : ∀ u, System (V u) A B) : Prop where
  next : ∀ (p : ∀ u, V u), Count k x (Games.atIndex v p) → ∀ a,
    Count k x (Games.atIndex v (fun u => (S u).graph.next (p u) a))
  incoming : ∀ (p : ∀ u, V u), Count k x (Games.atIndex v p) → ∀ a,
    Selects k x (fun u => (S u).graph.incoming (p u) a)
  rel : ∀ (p : ∀ u, V u), Count k x (Games.atIndex v p) → ∀ a,
    Selects k x (fun u => (S u).rel (p u,a))

theorem Ports.run (h : Ports k x v S) (j : Count k x (Games.atIndex v p)) (t : List A) :
    Count k x (Games.atIndex v (fun u => ((S u).graph.run (p u) t).1)) ∧
    Selects k x (fun u => ((S u).graph.run (p u) t).2) := by
  induction t generalizing p with
  | nil => exact ⟨j,Selects.const k x []⟩
  | cons a t ih =>
    obtain ⟨n,w⟩ := ih (h.next p j a)
    exact ⟨n,(w.pair (h.incoming p j a)).map (fun z => z.1 ++ [z.2])⟩

variable [Inhabited A] {d : ℕ}

theorem Ports.pass (h : Ports k x v S) (j : Count k x (Games.atIndex v p))
    (t : List A) (s : Split d) (a b : PortWalk.Table A B d) :
    Selects k x (fun u => (S u).pass (p u) t s a b) := by
  let pos := fun u => ((S u).graph.run (p u) (t.take s.1.val)).1
  let port := (t.drop s.1.val).headD default
  have i := (h.run j (t.take s.1.val)).1
  have test := h.rel pos i port
  have w := (h.run (h.next pos i port) ((t.drop (s.1.val+1)).take s.2.val)).2
  exact (test.pair w).map fun z => z.1 (fetch a (t.take s.1.val),fetch b z.2)

end CubicHP.Machine.Stack.Walks
