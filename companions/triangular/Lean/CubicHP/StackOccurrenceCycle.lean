module

public import CubicHP.StackOccurrenceOrder

/-! Compute the exact matching successor, wrapping around at the end of its own variable group. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Forms

open Amplify Clause Constraint
variable {U R : Type} {k : U → R} {x : U → Tape}
    {l m : U → ℕ} {F : ∀ u, Formula (l u) (m u)}

open Positions Expansion Normalize
variable {o : ∀ u, Occ (l u)}

theorem Ready.rotate (h : Ready k x F)
    (idx : Count k x (fun u => (Edges.index (o u)).val)) :
    Count k x (fun u => (Edges.index ((cycle (F u)).next (o u))).val) := by
  let p := fun u => problem (F u) (h.pos u)
  let v := fun u => (F u).var (o u)
  let i := fun u => place (p u) (o u)
  have a := Positions.address (p := p) (o := o) h.supply idx
  have n := total (p := p) (j := v) h.supply a
  have b := rank_fast (p := p) (o := o) (j := v) h.supply a idx
  have c : Count k x (fun u => (i u).val) := b.congr fun _ => place_eq _ _
  have d := c.succ.modulo n (fun u => (i u).pos)
  apply (point_fast (p := p) (j := v) (i := fun u => advance (i u)) h.supply a d).congr
  intro u
  exact congrArg (fun t => (Edges.index t).val)
    (cyclic (F u) (v u) (o u) rfl (i u) (place_eq (p u) (o u))).symm

end CubicHP.Machine.Stack.Forms
