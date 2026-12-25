module

public import CubicHP.StackOneLength
public import CubicHP.LayoutSelectRows

/-! Construct both groups of selector gates from a length flag, branch and table dimensions. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Pins

open Sim Wires.Layout
variable {U V R : Type} {k : U → R} {x : U → Tape}

variable {X : U → Type} {N p m : U → ℕ}
    {t : ∀ u, Fin (N u) → X u} {v : ∀ u, Fin (N u) → Gen (X u)}
    {ρ : ∀ u, X u → ℕ} {j : ∀ u, Fin (N u)}

theorem index_fast {i : U → ℕ} (price : Count k x p) (base : Count k x m)
    (idx : Count k x i) : Count k x (fun u => indexBlock (p u) (m u) (i u)) :=
  base.add (idx.mul price.succ)

theorem fixed_gate {l r : U → ℕ} (a : Count k x l) (b : Count k x r)
    (op : Bool → Bool → Bool) :
    Rows k x (fun u => [⟨l u,r u,operation op⟩]) :=
  Table.single (Layout.record (g := fun u => ⟨l u,r u,operation op⟩) a b
    (Layout.Gates.const _ _ _))

theorem left_rows (flag : Count k x (fun u => ρ u (t u (j u))))
    (a : Layout.Emits k x
      (fun u => v u (j u) (indexBlock (p u) (m u) (j u).val) (ρ u))) :
    Rows k x (fun u => leftRows (t u) (v u) (p u) (m u) (ρ u) (j u)) :=
  (Rows.of_emit a).append (fixed_gate flag a.out (· && ·))

theorem right_rows (flag : Count k x (fun u => ρ u (t u (j u))))
    (num : Count k x N) (price : Count k x p) (base : Count k x m)
    (idx : Count k x (fun u => (j u).val)) :
    Rows k x (fun u => rightRows (t u) (p u) (m u) (ρ u) (j u)) := by
  have a := (index_fast price base idx).add price
  have b := (index_fast price base idx.succ).add
    (price.add ((num.sub idx.succ).mul (price.add (.const k x 3))))
  exact (fixed_gate flag b.pred (fun y z => (!y) && z)).append (fixed_gate a b (· || ·))

open BinarySource

def flagVar {n : ℕ} (j : Fin (n+1)) : Fin (bits n) := finSumFinEquiv (.inr j)

theorem flag_address {n : U → ℕ} (a : Count k x n) (i : ∀ u, Fin (n u+1))
    (b : Count k x (fun u => (i u).val)) :
    Count k x (fun u => Wires.Layout.slot (flagVar (i u))) := by
  apply ((bit_count a).sub (a.add b).succ).congr
  intro u
  rfl

end CubicHP.Machine.Stack.Pins
