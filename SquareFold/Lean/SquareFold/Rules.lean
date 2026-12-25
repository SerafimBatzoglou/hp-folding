module

public import SquareFold.Distance

/-! The interval certificate language. The local checker sees only
compressed lengths and the two available rays. The split distances are
read from auxiliary H ranks when a hook or second partner is used. -/
@[expose] public section
namespace SquareFold.Circle
open Rung

structure Mask where
  rays : Rays
  [left : Decidable rays.left]
  [right : Decidable rays.right]

attribute [instance] Mask.left Mask.right

def mask (l r : Prop) [Decidable l] [Decidable r] : Mask :=
  @Mask.mk ⟨l,r⟩ (inferInstanceAs (Decidable l)) (inferInstanceAs (Decidable r))

def fresh := mask True True

/-- d and e are the full advances. a and c measure to the respective
intermediate marks from the current rung. -/
structure Data where
  d : ℤ
  e : ℤ
  a : ℤ
  c : ℤ
deriving Repr

def Data.b (z : Data) := z.d-z.a
def Data.f (z : Data) := z.e-z.c

inductive Rule where
  | link | low | high | swap | right | left
  | hookL | hookR | both | plusR | plusL
deriving Repr, DecidableEq

namespace Rule
variable (r : Mask) (z : Data)

def oddArm (x y : ℤ) := 3 ≤ x ∧ 3 ≤ y ∧ x%2=1 ∧ y%2=1
def evenPair (z : Data) := 2 ≤ z.d ∧ 2 ≤ z.e ∧ z.d%2=0 ∧ z.e%2=0
def plus (x y v : ℤ) (p : Prop) :=
  4 ≤ x ∧ 2 ≤ y ∧ x%2=y%2 ∧ (y%2=1 ∨ y=2 ∨ p ∨ 6 ≤ x) ∧ 2 ≤ v ∧ v%2=0

def valid : Rule → Prop
  | link => evenPair z
  | low => oddArm z.d z.e
  | high => 4 ≤ z.d ∧ 4 ≤ z.e ∧ z.d%2=0 ∧ z.e%2=0
  | swap => 1 ≤ z.d ∧ 1 ≤ z.e ∧ z.d%2=1 ∧ z.e%2=1 ∧
      (1 < z.d → r.rays.left) ∧ (1 < z.e → r.rays.right)
  | right => evenPair z ∧ (2 < z.d → r.rays.left) ∧ r.rays.right
  | left => evenPair z ∧ r.rays.left ∧ (2 < z.e → r.rays.right)
  | hookL => r.rays.left ∧ oddArm z.a z.b ∧ 4 ≤ z.e ∧ z.e%2=0
  | hookR => r.rays.right ∧ oddArm z.c z.f ∧ 4 ≤ z.d ∧ z.d%2=0
  | both => r.rays.left ∧ r.rays.right ∧ oddArm z.a z.b ∧ oddArm z.c z.f
  | plusR => plus z.d z.c z.f r.rays.right
  | plusL => plus z.e z.a z.b r.rays.left

instance (k : Rule) : Decidable (valid r z k) := by
  cases k <;> simp only [valid,evenPair,oddArm,plus] <;> infer_instance

def out : Rule → Mask
  | link => mask (r.rays.left ∨ z.d=2) (r.rays.right ∨ z.e=2)
  | swap => mask (z.d=1) (z.e=1)
  | right => mask False (z.e=2)
  | left => mask (z.d=2) False
  | plusR => mask False (z.f=2)
  | plusL => mask (z.b=2) False
  | _ => fresh

def bonus : Rule → ℕ
  | link | low | high => 0
  | swap => Layer.point z.d + Layer.point z.e
  | both => 3
  | _ => 1

end Rule

/-- Auxiliary distances need the stretch law only when positive.
This lets ordinary links ignore the auxiliary rank fields. -/
structure Extends (z t : Data) : Prop where
  d : Stretch z.d t.d
  e : Stretch z.e t.e
  a : 0 < z.a → Stretch z.a t.a
  b : 0 < z.b → Stretch z.b t.b
  c : 0 < z.c → Stretch z.c t.c
  f : 0 < z.f → Stretch z.f t.f

end SquareFold.Circle
