module

public import CubicHP.StackTowerPairs

/-! Bounded calls with four ordered children and uniform local programs. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Quad

open NPComplete.CookLevin
variable {A U R : Type} {k : U → R} {x : U → Tape}

structure Jobs (A : Type) where
  level : A → ℕ
  input : A → Tape
  answer : A → Tape
  child : A → Fin 4 → A
  lower : ∀ a t, level (child a t) = level a - 1
  small : ∀ a t, (input (child a t)).length ≤ (input a).length
  short : ∀ a, (answer a).length ≤ (input a).length

structure Programs (D : Jobs A) : Prop where
  down : ∀ {U R : Type} {k : U → R} {x : U → Tape} (a : U → A),
    (∀ u, 0 < D.level (a u)) →
    Count k x (fun u => D.level (a u)) →
    Fast k x (fun u => D.input (a u)) →
    ∀ t, Fast k x (fun u => D.input (D.child (a u) t))
  leaf : ∀ {U R : Type} {k : U → R} {x : U → Tape} (a : U → A),
    (∀ u, D.level (a u) = 0) →
    Fast k x (fun u => D.input (a u)) →
    Fast k x (fun u => D.answer (a u))
  up : ∀ {U R : Type} {k : U → R} {x : U → Tape} (a : U → A),
    (∀ u, 0 < D.level (a u)) →
    Count k x (fun u => D.level (a u)) →
    Fast k x (fun u => D.input (a u)) →
    (∀ t, Fast k x (fun u => D.answer (D.child (a u) t))) →
    Fast k x (fun u => D.answer (a u))

namespace Jobs
variable (D : Jobs A)

def slot (j : ℕ) : Fin 4 := ⟨j % 4,Nat.mod_lt _ (by decide)⟩

def node (a : A) : ℕ → ℕ → A
  | 0, _ => a
  | i+1, j => D.child (node a i (j/4)) (slot j)

theorem atDepth (a : A) (i j : ℕ) :
    D.level (D.node a i j) = D.level a - i := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih => rw [node,D.lower,ih,Nat.sub_sub]

theorem fits (a : A) (i j : ℕ) :
    (D.input (D.node a i j)).length ≤ (D.input a).length := by
  induction i generalizing j with
  | zero => exact le_rfl
  | succ i ih => exact (D.small _ _).trans (ih _)

theorem descend (a : A) (i j : ℕ) (t : Fin 4) :
    D.node a (i+1) (4*j+t.val) = D.child (D.node a i j) t := by
  have e : slot (4*j+t.val) = t := Fin.ext (by dsimp [slot]; omega)
  rw [node,e,show (4*j+t.val)/4 = j by omega]

end Jobs

end CubicHP.Machine.Stack.Quad
