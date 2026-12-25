module

public import CubicHP.StackCascadePath

/-! At each level retain just the ancestor of the requested leaf. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Coding

open CubicHP.Code
variable {r : ℕ}

variable {h : ℕ}

def atLevel (γ : Family r) (j : ℕ) (v : Alphabet r h) (i : ℕ) : Alphabet r i :=
  if _lt : i < h then γ i (atLevel γ j v (i+1),digit r i j)
  else if eq : h = i then eq ▸ v else fun _ => false
termination_by h-i

theorem atRoot (γ : Family r) (j : ℕ) (v : Alphabet r h) : atLevel γ j v h = v := by
  rw [atLevel]
  simp

theorem lower (γ : Family r) (j : ℕ) (v : Alphabet r h) (i : ℕ) (lt : i < h) :
    atLevel γ j v i = γ i (atLevel γ j v (i+1),digit r i j) := by
  rw [atLevel,dite_eq_left lt]

theorem continuation (γ : Family r) (j : ℕ) (v : Alphabet r h) (i : ℕ) (b : i ≤ h) :
    leaf γ j i (atLevel γ j v i) = atLevel γ j v 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [leaf,← lower γ j v i b]
    exact ih (Nat.le_of_succ_le b)

theorem atZero (γ : Family r) (j : ℕ) (v : Alphabet r h) :
    atLevel γ j v 0 = leaf γ j h v := by
  have q := continuation γ j v h le_rfl
  rw [atRoot] at q
  exact q.symm

end CubicHP.Machine.Stack.Coding
