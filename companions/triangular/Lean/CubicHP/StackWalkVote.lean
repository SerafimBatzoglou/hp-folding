module

public import CubicHP.StackWalkCompile

/-! The exact independent averages and plurality tie order are fixed functions of the sampled predictions. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Walks

open Amplify PortWalk LongCode
variable {U R A B : Type} {k : U → R} {x : U → Tape}
  {V : U → Type} {v : ∀ u, Numbering (V u)}
  {S : ∀ u, System (V u) A B} {p : ∀ u, V u}

variable {d : ℕ} [Inhabited A]
    {y : ∀ u, V u → PortWalk.Table A B d}

def Predictions (k : U → R) (x : U → Tape)
    {V : U → Type} (v : ∀ u, Numbering (V u)) (y : ∀ u, V u → PortWalk.Table A B d) :=
  ∀ (p : ∀ u, V u), Count k x (Games.atIndex v p) → Selects k x (fun u => y u (p u))

theorem Ports.predict (h : Ports k x v S) (b : Predictions k x v y)
    (i : Count k x (Games.atIndex v p)) (t : List A) :
    Selects k x (fun u => (S u).graph.predict (PortWalk.read (y u)) (p u) t) := by
  obtain ⟨pos,w⟩ := h.run i t
  exact ((b _ pos).pair w).map fun z => fetch z.1 z.2

variable [Fintype A] [DecidableEq B] [Fintype B] [Inhabited B]

omit [Fintype B] in
theorem Ports.vote (h : Ports k x v S) (b : Predictions k x v y)
    (i : Count k x (Games.atIndex v p)) (c : B) (n : ℕ) :
    Selects k x (fun u => (S u).graph.vote (PortWalk.read (y u)) (p u) c n) := by
  have t := Selects.assemble (y := fun u (w : PortWalk.Tape A n) =>
    (S u).graph.predict (PortWalk.read (y u)) (p u) (List.ofFn w))
    (fun _ => h.predict b i _)
  exact t.map fun z => Mix.mean fun w => same (z w) c

theorem Ports.round (h : Ports k x v S) (b : Predictions k x v y)
    (i : Count k x (Games.atIndex v p)) (o : LongCode.Order B) :
    Selects k x (fun u => (S u).round o (y u) (p u)) := by
  have avg (c : B) : Selects k x
      (fun u => (S u).graph.support (PortWalk.read (y u)) d (p u) c) := by
    have t := Selects.assemble (y := fun u (j : Fin (d+1)) =>
      (S u).graph.vote (PortWalk.read (y u)) (p u) c j.val) (fun _ => h.vote b i _ _)
    exact t.map Mix.mean
  have all := Selects.assemble (y := fun u =>
    (S u).graph.support (PortWalk.read (y u)) d (p u)) avg
  exact all.map fun t => winner t o.start o.items

end CubicHP.Machine.Stack.Walks
