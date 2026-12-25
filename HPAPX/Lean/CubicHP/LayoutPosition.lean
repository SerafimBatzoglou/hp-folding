module

public import CubicHP.LayoutBatch

/-! Prefix costs and the exact last occurrence of a positive-cost named wire. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Clause
variable {X Y : Type} [DecidableEq Y]

theorem expr_size (e : Expr X) (n : ℕ) (ρ : X → ℕ) :
    (expr e n ρ).rows.length = e.cost := by
  induction e generalizing n with
  | var x => rfl
  | gate f a b l r =>
    simp only [expr,combine,List.length_append,List.length_singleton,l,r,Expr.cost]

theorem final_slot (e : Expr X) (n : ℕ) (ρ : X → ℕ) (a : 0 < e.cost) :
    (expr e n ρ).out = n+e.cost-1 := by
  cases e with
  | var x => exact (Nat.lt_irrefl _ a).elim
  | gate f a b =>
    simp only [expr,combine,expr_size,Expr.cost]
    omega

theorem layer_size (f : Y → Expr X) (l : List Y) (n : ℕ) (ρ : X → ℕ) (δ : Y → ℕ) :
    (layer f l n ρ δ).rows.length = price f l := by
  induction l generalizing n δ with
  | nil => rfl
  | cons y l ih =>
    simp only [layer,List.length_append,ih,expr_size]
    rfl

theorem layer_append (f : Y → Expr X) (l r : List Y) (n : ℕ) (ρ : X → ℕ) (δ : Y → ℕ) :
    layer f (l ++ r) n ρ δ =
      let a := layer f l n ρ δ
      let b := layer f r (n + price f l) ρ a.locations
      ⟨a.rows ++ b.rows,b.locations⟩ := by
  induction l generalizing n δ with
  | nil => simp [layer,price]
  | cons y l ih =>
    have eq : price f (y::l) = (f y).cost+price f l := rfl
    simp only [List.cons_append,layer,ih,List.append_assoc,eq,expr_size,Nat.add_assoc]

theorem untouched (f : Y → Expr X) (l : List Y) (n : ℕ) (ρ : X → ℕ) (δ : Y → ℕ)
    (y : Y) (h : y ∉ l) : (layer f l n ρ δ).locations y = δ y := by
  induction l generalizing n δ with
  | nil => rfl
  | cons i t ih =>
    simp only [List.mem_cons,not_or] at h
    simp only [layer,ih _ _ h.2,ite_eq_right h.1]

theorem position (f : Y → Expr X) (l r : List Y) (n : ℕ) (ρ : X → ℕ) (δ : Y → ℕ)
    (y : Y) (h : y ∉ r) (pos : 0 < (f y).cost) :
    (layer f (l ++ y::r) n ρ δ).locations y = n + price f l + (f y).cost - 1 := by
  simp only [layer_append,layer,untouched _ _ _ _ _ y h,ite_true,final_slot _ _ _ pos]

end CubicHP.Wires.Layout
