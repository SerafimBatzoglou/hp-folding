module

public import CubicHP.MachineSource

/-! Expression compilation with wire weakening and a continuation. Each binary operation costs exactly one gate. -/
@[expose] public section
namespace CubicHP.Wires

open Clause Amplify

inductive Expr (X : Type) where
  | var : X → Expr X
  | gate : (Bit → Bit → Bit) → Expr X → Expr X → Expr X

namespace Expr
variable {X Y : Type}

def eval (σ : X → Bit) : Expr X → Bit
  | .var x => σ x
  | .gate f a b => f (eval σ a) (eval σ b)

def cost : Expr X → ℕ
  | .var _ => 0
  | .gate _ a b => a.cost + b.cost + 1


abbrev Cont (n : ℕ) := ∀ {m : ℕ}, (Fin n → Fin m) → Fin m → Circuit m

def emit {n : ℕ} (e : Expr X) (ρ : X → Fin n) (k : Cont n) : Circuit n :=
  match e with
  | .var x => k id (ρ x)
  | .gate f a b =>
    a.emit ρ (fun α u =>
      b.emit (α ∘ ρ) (fun β v =>
        .gate ⟨β u,v,f⟩ (k (Fin.succ ∘ β ∘ α) 0)))

theorem spec (e : Expr X) {n : ℕ} (ρ : X → Fin n) (k : Cont n) (z : Assignment n)
    (out : Bool) (count : ℕ)
    (h : ∀ {m} (α : Fin n → Fin m) (i : Fin m) (y : Assignment m),
      y ∘ α = z → y i = e.eval (z ∘ ρ) →
      (k α i).run y = out ∧ (k α i).gates = count) :
    (e.emit ρ k).run z = out ∧ (e.emit ρ k).gates = count + e.cost := by
  induction e generalizing n count with
  | var x => exact h id _ z rfl rfl
  | gate f a b ia ib =>
    rw [emit,cost,show count + (a.cost + b.cost + 1) = (count+1+b.cost)+a.cost by omega]
    apply ia
    intro m α u y eq hu
    apply ib
    intro l β v t eq' hv
    have uv : t (β u) = a.eval (z ∘ ρ) := (congrFun eq' u).trans hu
    rw [← Function.comp_assoc,eq] at hv
    rw [Circuit.run,Circuit.gates]
    have r := h (Fin.succ ∘ β ∘ α) 0 (Fin.cons (f (t (β u)) (t v)) t)
      (by funext j; simp [← congrFun eq j,← congrFun eq' (α j)])
      (by simp [eval,uv,hv])
    exact ⟨r.1,congrArg Nat.succ r.2⟩

end Expr

end CubicHP.Wires
