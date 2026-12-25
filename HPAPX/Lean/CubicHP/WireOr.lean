module

public import CubicHP.HaltTape

/-! A bounded disjunction of Boolean tests, compiled from actual binary gates. -/
@[expose] public section
namespace CubicHP.Wires

open Clause
variable {X I : Type}

/-- An indicator bit computed from decidable data. -/
def flag (p : Prop) [Decidable p] : Bit := if p then 1 else 0

@[simp] theorem flag_iff (p : Prop) [Decidable p] : flag p = 1 ↔ p := by
  by_cases h : p <;> simp [flag,h]

namespace Expr
def lit (x : X) (b : Bit) : Expr X := .gate (fun _ _ => b) (.var x) (.var x)
def both (a b : Expr X) : Expr X := .gate (fun i j => flag (i = 1 ∧ j = 1)) a b
def either (a b : Expr X) : Expr X := .gate (fun i j => flag (i = 1 ∨ j = 1)) a b

def any (x : X) (e : I → Expr X) : List I → Expr X
  | [] => lit x 0
  | i::l => either (e i) (any x e l)

theorem eval_any (x : X) (e : I → Expr X) (l : List I) (z : X → Bit) :
    (any x e l).eval z = 1 ↔ ∃ i ∈ l, (e i).eval z = 1 := by
  induction l with
  | nil => simp [any,lit,eval]
  | cons i t ih => simp [any,either,eval,ih]

theorem cost_any (x : X) (e : I → Expr X) (l : List I) (b : ℕ) (h : ∀ i, (e i).cost ≤ b) :
    (any x e l).cost ≤ 1+l.length*(b+1) := by
  induction l with
  | nil => simp [any,lit,cost]
  | cons i t ih =>
    rw [any,either,cost,List.length_cons,Nat.succ_mul]
    have := h i
    omega

end Expr

theorem bit_ext {a b : Bit} (e : a = 1 ↔ b = 1) : a = b :=
  (show ∀ u v : Bit, (u = 1 ↔ v = 1) → u = v by decide) a b e

end CubicHP.Wires
