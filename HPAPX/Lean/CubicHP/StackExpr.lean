module

public import CubicHP.StackStreams

/-! Compile a dependent family of expressions at any computed starting address. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U V R : Type} {k : U → R} {x : U → Tape}

open Wires
variable {X : U → Type} {ρ : ∀ u, X u → ℕ} {a b : ∀ u, Expr (X u)}

def Built (k : U → R) (x : U → Tape) {X : U → Type}
    (ρ : ∀ u, X u → ℕ) (a : ∀ u, Expr (X u)) :=
  ∀ (m : U → ℕ), Count k x m → Layout.Emits k x (fun u => expr (a u) (m u) (ρ u))

theorem Built.var {j : ∀ u, X u} (c : Count k x (fun u => ρ u (j u))) :
    Built k x ρ (fun u => .var (j u)) := fun _ _ => Layout.Emits.wire c

theorem Built.gate {op : U → Layout.Op} (g : Layout.Gates k x op)
    (ha : Built k x ρ a) (hb : Built k x ρ b) :
    Built k x ρ (fun u => .gate (op u) (a u) (b u)) := by
  intro m c
  have l := ha m c
  have r := hb _ (c.add l.len)
  exact l.gate r c g

theorem Built.lit {j : ∀ u, X u} (c : Count k x (fun u => ρ u (j u))) (b : Clause.Bit) :
    Built k x ρ (fun u => Expr.lit (j u) b) :=
  Built.gate (.const k x _) (Built.var c) (Built.var c)

theorem Built.both (ha : Built k x ρ a) (hb : Built k x ρ b) :
    Built k x ρ (fun u => Expr.both (a u) (b u)) :=
  ha.gate (.const k x _) hb

theorem Built.any {I : Type} {j : ∀ u, X u} (c : Count k x (fun u => ρ u (j u)))
    (l : List I) {f : ∀ u, I → Expr (X u)} (h : ∀ i, Built k x ρ (fun u => f u i)) :
    Built k x ρ (fun u => Expr.any (j u) (f u) l) := by
  induction l with
  | nil => exact Built.lit c _
  | cons i l ih => exact Built.gate (.const k x _) (h i) ih

theorem Built.cond {g : U → Prop} [DecidablePred g] (t : Fast k x (fun u => [decide (g u)]))
    (ha : Built k x ρ a) (hb : Built k x ρ b) :
    Built k x ρ (fun u => if g u then a u else b u) := by
  intro m c
  apply (t.guard (ha m c) (hb m c)).congr
  intro u
  by_cases e : g u <;> simp [e]

end CubicHP.Machine.Stack.Pins
