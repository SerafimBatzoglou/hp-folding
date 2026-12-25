module

public import CubicHP.LayoutSplice

/-! Wire tables for one complete layer, including duplicate writes and zero-gate expressions. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Clause Amplify

variable {X Y : Type} [DecidableEq Y] {n : ℕ}

structure Layer (Y : Type) where
  rows : List Row
  locations : Y → ℕ

def layer (f : Y → Expr X) :
    List Y → ℕ → (X → ℕ) → (Y → ℕ) → Layer Y
  | [], _, _, δ => ⟨[],δ⟩
  | i::l, n, ρ, δ =>
    let b := expr (f i) n ρ
    let r := layer f l (n+b.rows.length) ρ (fun j => if j = i then b.out else δ j)
    ⟨b.rows ++ r.rows,r.locations⟩

theorem batched (f : Y → Expr X) (l : List Y) (ρ : X → Fin n) (δ : Y → Fin n)
    (p : Device Y) (d : Gen Y) (h : Makes p d) :
    let a := layer f l n (slot ∘ ρ) (slot ∘ δ)
    lower (batch f l ρ δ p.build) = front a.rows (d (n+a.rows.length) a.locations) := by
  induction l generalizing n with
  | nil =>
    simp only [batch,layer,List.length_nil,Nat.add_zero,front_nil]
    exact h δ
  | cons i l ih =>
    let b := expr (f i) n (slot ∘ ρ)
    let r := layer f l (n+b.rows.length) (slot ∘ ρ)
      (fun j => if j = i then b.out else slot (δ j))
    rw [batch]
    change _ = front (b.rows ++ r.rows) (d (n+(b.rows ++ r.rows).length) r.locations)
    rw [← front_add,List.length_append,← Nat.add_assoc]
    apply emit
    intro m α u eq hu eu
    change m = n+b.rows.length at eq
    subst m
    rw [ih]
    have E : slot ∘ (fun j => if j = i then u else α (δ j)) =
        (fun j => if j = i then b.out else slot (δ j)) := by
      funext j
      by_cases e : j = i <;> simp only [Function.comp_apply,e,↓reduceIte,hu _,eu,b]
    rw [hu.comp,E]

def before (d : Gen Y) (start : X) (l : List Y) (f : Y → Expr X) : Gen X := fun n ρ =>
  let a := layer f l n ρ (fun _ => ρ start)
  front a.rows (d (n+a.rows.length) a.locations)

theorem Makes.before {p : Device Y} {d : Gen Y} (h : Makes p d) (start : X)
    (l : List Y) (all : ∀ i, i ∈ l) (f : Y → Expr X) :
    Makes (p.before start l all f) (Layout.before d start l f) :=
  fun ρ => batched f l ρ (fun _ => ρ start) p d h

end CubicHP.Wires.Layout
