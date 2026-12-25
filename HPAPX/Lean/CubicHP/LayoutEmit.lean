module

public import CubicHP.LayoutRows

/-! Generate flat expression blocks and prove their exact identity with emitted circuits. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Clause Amplify

variable {X : Type} {n : ℕ}

abbrev Gen (X : Type) := ℕ → (X → ℕ) → Block

def combine (f : Bit → Bit → Bit) (a b : Gen X) : Gen X := fun n ρ =>
  let l := a n ρ
  let m := n + l.rows.length
  let r := b m ρ
  ⟨l.rows ++ r.rows ++ [⟨l.out,r.out,f⟩],m + r.rows.length⟩

def expr : Expr X → Gen X
  | .var x => fun _ ρ => ⟨[],ρ x⟩
  | .gate f a b => combine f (expr a) (expr b)

def Keeps {m : ℕ} (α : Fin n → Fin m) := ∀ j, slot (α j) = slot j

theorem Keeps.comp {m : ℕ} {α : Fin n → Fin m} (h : Keeps α) (ρ : X → Fin n) :
    slot ∘ (α ∘ ρ) = slot ∘ ρ := funext fun _ => h _

def Follows (k : Expr.Cont n) (b rest : Block) : Prop :=
  ∀ {m} (α : Fin n → Fin m) (i : Fin m),
    m = n + b.rows.length → Keeps α → slot i = b.out → lower (k α i) = rest

theorem emit (e : Expr X) (ρ : X → Fin n) (k : Expr.Cont n) (rest : Block)
    (h : Follows k (expr e n (slot ∘ ρ)) rest) :
    lower (e.emit ρ k) = front (expr e n (slot ∘ ρ)).rows rest := by
  induction e generalizing n rest with
  | var x =>
    rw [Expr.emit,expr,front_nil]
    exact h id _ rfl (fun _ => rfl) rfl
  | gate f a b ia ib =>
    let l := expr a n (slot ∘ ρ)
    let r := expr b (n+l.rows.length) (slot ∘ ρ)
    let g : Row := ⟨l.out,r.out,f⟩
    rw [Expr.emit,expr,combine]
    change _ = front (l.rows ++ r.rows ++ [g]) rest
    rw [← front_add,← front_add]
    apply ia
    intro m α u eq hu eu
    change m = n+l.rows.length at eq
    subst m
    have E : expr b (n+l.rows.length) (slot ∘ (α ∘ ρ)) = r := by
      rw [hu.comp]
    rw [show r.rows = _ from congrArg Block.rows E.symm]
    apply ib
    intro t β v eq' hv ev
    rw [E] at eq' ev
    rw [lower,h (Fin.succ ∘ β ∘ α) 0 (by
      change t+1 = n + (l.rows ++ r.rows ++ [g]).length
      simp only [List.length_append,List.length_singleton]
      omega) (by intro j; simp only [Function.comp_apply,old,hv _,hu _])
        (by rw [fresh]; exact eq')]
    simp only [row,hv u,eu,ev]
    rfl

end CubicHP.Wires.Layout
