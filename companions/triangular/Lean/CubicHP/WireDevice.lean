module

public import CubicHP.WireBatch

/-! An executable circuit with a named set of input wires and an exact gate count. -/
@[expose] public section
namespace CubicHP.Wires

open Clause Amplify
variable {X Y : Type}

structure Device (X : Type) where
  build : Next X
  run : (X → Bit) → Bool
  cost : ℕ
  spec : ∀ {n} (ρ : X → Fin n) (z : Assignment n),
    (build ρ).run z = run (z ∘ ρ) ∧ (build ρ).gates = cost

namespace Device

def last (e : Expr X) : Device X where
  build ρ := e.emit ρ (fun _ i => .out i)
  run z := decide (e.eval z = 1)
  cost := e.cost
  spec ρ z := by
    have h := e.spec ρ (fun _ i => .out i) z (decide (e.eval (z ∘ ρ) = 1)) 0
      (fun _ _ y _ v => by simp [Circuit.run,Circuit.gates,v])
    simpa only [Nat.zero_add] using h

def before [DecidableEq Y] (p : Device Y) (start : X) (l : List Y) (all : ∀ i, i ∈ l)
    (f : Y → Expr X) : Device X where
  build ρ := batch f l ρ (fun _ => ρ start) p.build
  run z := p.run fun i => (f i).eval z
  cost := p.cost + price f l
  spec ρ z := by
    apply batch_spec
    intro m β w hw
    have h := p.spec β w
    have eq : w ∘ β = fun i => (f i).eval (z ∘ ρ) := by
      funext i
      simpa only [ite_eq_left (all i),Function.comp_apply] using hw i
    rw [eq] at h
    exact h

theorem price_le (l : List Y) (f : Y → Expr X) (b : ℕ) (h : ∀ i, (f i).cost ≤ b) :
    price f l ≤ l.length * b := by
  induction l with
  | nil => simp [price]
  | cons a t ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (h a) ih
end Device

end CubicHP.Wires
