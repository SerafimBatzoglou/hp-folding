module

public import CubicHP.StackInlet
public import CubicHP.LayoutGroups

/-! Assemble a whole layer from fixed-state generators and a uniform cell generator. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U V R : Type} {k : U → R} {x : U → Tape}

open Wires
variable {M : Computer} (E : Enumeration M) {p : Rates} {n m : U → ℕ}
  {X : U → Type} {ρ : ∀ u, X u → ℕ} {g : ∀ u, Pin M (n u) → Expr (X u)}

theorem fixed_list {Y : U → Type} [∀ u, DecidableEq (Y u)]
    {F : ∀ u, Y u → Expr (X u)} {I : Type} (l : List I) (f : ∀ u, I → Y u)
    (a : ∀ i, Built k x ρ (fun u => F u (f u i)))
    (b : Count k x m) (δ : ∀ u, Y u → ℕ) :
    Rows k x (fun u => (Wires.Layout.layer (F u) (l.map (f u)) (m u) (ρ u) (δ u)).rows) := by
  induction l generalizing m δ with
  | nil => exact Rows.nil _ _
  | cons i l ih =>
    have p := a i _ b
    simp only [List.map_cons,Wires.Layout.layer]
    exact (Rows.of_emit p).append (ih (b.add p.len) _)

theorem column (b : Count k x m) (i : ∀ u, Cell (n u))
    (h : ∀ s, Built k x ρ (fun u => g u (.inr (i u,s)))) :
    Rows k x (fun u => segment (g u) (m u) (ρ u) (i u)) :=
  fixed_list (F := g) symbols (fun u s => .inr (i u,s)) h b (fun _ _ => 0)

theorem assemble (a : Count k x n) (b : Count k x m)
    (price : ∀ u, Prices p (g u)) (δ : ∀ u, Pin M (n u) → ℕ)
    (q : ∀ st, Built k x ρ (fun u => g u (.inl st)))
    (t : ∀ (W : Type) (f : W → U) (z : W → Tape) (i : ∀ v, Cell (n (f v))),
      Fast (fun v => k (f v)) z (fun v => x (f v)) →
      Count (fun v => k (f v)) z (fun v => (i v).val) →
      ∀ s, Built (fun v => k (f v)) z (fun v => ρ (f v))
        (fun v => g (f v) (.inr (i v,s)))) :
    Rows k x (fun u => (Wires.Layout.layer (g u) (E.pins (n u)) (m u) (ρ u) (δ u)).rows) := by
  simp only [fun u => (price u).ordered E (m u) (ρ u) (δ u)]
  refine Rows.append (fixed_list (F := g) E.states (fun _ => Sum.inl) q b δ) ?_
  apply Rows.all (((Count.const k x 2).mul a).succ)
  intro W f z i src idx
  have w := (count_from b src).add (earlier E p (count_from a src) idx)
  exact column (g := fun v => g (f v)) w i (t W f z i src idx)

end CubicHP.Machine.Stack.Pins
