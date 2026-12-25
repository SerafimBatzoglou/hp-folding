module

public import CubicHP.WireExpr

/-! A layer keeps the original input wires while emitting all new outputs. -/
@[expose] public section
namespace CubicHP.Wires

open Clause Amplify
variable {X Y : Type} [DecidableEq Y]

abbrev Next (Y : Type) := ∀ {n : ℕ}, (Y → Fin n) → Circuit n

def batch (F : Y → Expr X) {n : ℕ} (l : List Y) (ρ : X → Fin n) (δ : Y → Fin n)
    (k : Next Y) : Circuit n :=
  match l with
  | [] => k δ
  | i::t => (F i).emit ρ fun α u =>
    batch F t (α ∘ ρ) (fun j => if j = i then u else α (δ j)) k

def price (F : Y → Expr X) (l : List Y) := (l.map fun i => (F i).cost).sum

theorem batch_spec (F : Y → Expr X) {n : ℕ} (l : List Y) (ρ : X → Fin n) (δ : Y → Fin n)
    (k : Next Y) (z : Assignment n) (out : Bool) (count : ℕ)
    (h : ∀ {m} (β : Y → Fin m) (w : Assignment m),
      (∀ j, w (β j) = if j ∈ l then (F j).eval (z ∘ ρ) else z (δ j)) →
      (k β).run w = out ∧ (k β).gates = count) :
    (batch F l ρ δ k).run z = out ∧ (batch F l ρ δ k).gates = count + price F l := by
  induction l generalizing n with
  | nil =>
    simpa only [batch,price,List.map_nil,List.sum_nil,Nat.add_zero] using h δ z (by simp)
  | cons i t ih =>
    have eq : count + price F (i::t) = count + price F t + (F i).cost := by
      simp only [price,List.map_cons,List.sum_cons]
      omega
    rw [batch,eq]
    apply Expr.spec
    intro m α u y rel v
    apply ih
    intro r β w hw
    apply h
    intro j
    rw [hw j,← Function.comp_assoc,rel]
    by_cases e : j = i
    · subst j
      simp [v]
    · simp [e,show y (α (δ j)) = z (δ j) from congrFun rel _]

end CubicHP.Wires
