module

public import CubicHP.StackWalkVote

/-! Pointwise polynomial recovery on the actual compiled ternary assignment, including every plurality vote. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Walks

open Amplify PortWalk LongCode
variable {U R A B : Type} {k : U → R} {x : U → Tape}
  {V : U → Type} {v : ∀ u, Numbering (V u)}
  {S : ∀ u, System (V u) A B} {p : ∀ u, V u}

variable [Fintype A] [DecidableEq A] [Inhabited A] [Fintype B] [DecidableEq B] [Inhabited B]
  [∀ u, Nonempty (V u)]

theorem tables_at (n : Count k x (fun u => (v u).n))
    (a : Numbering A) (b : Numbering B) (d : ℕ)
    (y : ∀ u, ((S u).result (v u) a b d).State)
    (t : Fast k x (fun u => binary (List.ofFn (y u)))) :
    Predictions k x v (fun u => (S u).obtainLabels (v u) a b d (y u)) := by
  intro q i
  exact Games.back (v := v) (i := fun u => trials (v u) a d)
    (G := fun u => (S u).power d) (tables a b d) n (trials_count (v := v) n a d) y t i

theorem Ports.recover (h : Ports k x v S) (n : Count k x (fun u => (v u).n))
    (a : Numbering A) (b : Numbering B) (d : ℕ)
    (y : ∀ u, ((S u).result (v u) a b d).State)
    (t : Fast k x (fun u => binary (List.ofFn (y u)))) (i : Count k x (Games.atIndex v p)) :
    Selects k x (fun u => (S u).recover (v u) a b d (y u) (p u)) :=
  h.round (tables_at (v := v) (S := S) n a b d y t) i b.order

end CubicHP.Machine.Stack.Walks
