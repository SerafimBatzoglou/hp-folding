module

public import CubicHP.StackWalkGame

/-! Long-code compilation of the powered game from indexed access to the normalized graph. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Walks

open Amplify PortWalk LongCode
variable {U R A B : Type} {k : U → R} {x : U → Tape}
  {V : U → Type} {v : ∀ u, Numbering (V u)}
  {S : ∀ u, System (V u) A B} {p : ∀ u, V u}

structure Available (k : U → R) (x : U → Tape) {V : U → Type}
    (v : ∀ u, Numbering (V u)) (S : ∀ u, System (V u) A B) : Prop where
  vertices : Count k x (fun u => (v u).n)
  ports : ∀ (W : Type) (f : W → U) (z : W → Tape),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Ports (fun w => k (f w)) z (fun w => v (f w)) (fun w => S (f w))

theorem trials_count (n : Count k x (fun u => (v u).n)) (a : Numbering A) (d : ℕ) :
    Count k x (fun u => (trials (v u) a d).n) :=
  n.mul (.const k x (a.n ^ steps d * steps d))

variable [Inhabited A] [Fintype A] [Fintype B]

theorem Available.power (h : Available k x v S) (a : Numbering A) (d : ℕ) :
    Games.Available k x v (fun u => trials (v u) a d) (fun u => (S u).power d) :=
  ⟨h.vertices,trials_count (v := v) h.vertices a d,
    fun W f z j src idx => (h.ports W f z src).edge a d j idx⟩

theorem Available.compile [∀ u, Nonempty (V u)]
    (h : Available k x v S) (a : Numbering A) (b : Numbering B) (d : ℕ) :
    Supplies k x (fun u => (S u).result (v u) a b d) :=
  (h.power a d).compile (tables a b d)

end CubicHP.Machine.Stack.Walks
