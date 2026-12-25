module

public import SquareFold.RowWeight

/-! Uniform machine for the deterministic first maximum. The loop
library checks one extra transition at the stopping index. -/
@[expose] public section
namespace SquareFold.Sweep.Time
open SquareHP CubicHP.Machine CubicHP.Machine.Stack
variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}

theorem arg_bound (f : ℕ → ℕ) (m : ℕ) : arg f m ≤ m := by
  rcases Nat.eq_zero_or_pos m with e|t
  · rw [e,arg]
  exact (arg_lt f t).le

theorem argmax (length : Count k x n) (f : U → ℕ → ℕ)
    (access : ∀ (V : Type) (g : V → U) (y : V → Tape) (i : V → ℕ),
      Fast (fun v => k (g v)) y (fun v => x (g v)) →
      Count (fun v => k (g v)) y i →
      (∀ v, i v ≤ n (g v)) →
      Count (fun v => k (g v)) y (fun v => f (g v) (i v))) :
    Count k x (fun u => arg (f u) (n u)) := by
  let a := fun u j => unary (arg (f u) j)
  apply Fast.fold (a := a) length (Fast.const k x [])
  · exact length.bound.range fun _ _ b => (arg_bound _ _).trans b
  have idx := Advance.index k x n a
  have state : Count (tag k n) (fun v => argument x a v.1 v.2.val)
      (fun v => arg (f v.1) v.2.val) := Advance.state k x n a
  have l := access (Visit n) Sigma.fst _ _ (Advance.source k x n a) state
    (fun v => (arg_bound _ _).trans (Nat.le_of_lt_succ v.2.isLt))
  have r := access (Visit n) Sigma.fst _ _ (Advance.source k x n a) idx
    (fun v => Nat.le_of_lt_succ v.2.isLt)
  exact ((Check.lt l r).choose idx state).congr fun v => by rw [arg]

abbrev Values (k : U → R) (x : U → Tape) (n : U → ℕ) (v : U → ℕ → ℕ) :=
  Counts k x (fun u (j : Fin (n u+1)) => v u j.val)

namespace Values
variable {v : U → ℕ → ℕ} {m : U → ℕ}

theorem read (h : Values k x n v) (i : Count k x m) (b : ∀ u, m u ≤ n u) :
    Count k x (fun u => v u (m u)) :=
  Counts.get h (fun u => ⟨m u,Nat.lt_succ_of_le (b u)⟩) i

theorem copy {V : Type} {y : V → Tape} (h : Values k x n v) (g : V → U)
    (src : Fast (fun z => k (g z)) y (fun z => x (g z))) :
    Values (fun z => k (g z)) y (fun z => n (g z)) (fun z => v (g z)) :=
  Counts.take h g src

end Values
end SquareFold.Sweep.Time
