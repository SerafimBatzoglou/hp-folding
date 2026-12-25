module

public import CubicHP.StackSplitAddress

/-! Generate every signed literal in the bounded-occurrence formula. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Forms

open Amplify Clause Constraint
variable {U R : Type} {k : U → R} {x : U → Tape}
    {l m : U → ℕ} {F : ∀ u, Formula (l u) (m u)}

open Expansion Positions Edges

variable {i : ∀ u, Fin (l u + size (l u)*2)}

theorem Ready.sign (h : Ready k x F) (t : Count k x (fun u => (i u).val)) (d : Fin 3) :
    Selects k x (fun u => (bounded (F u)).sign (i u,d)) := by
  apply Selects.of_count (Numbering.fin 2)
  change Count k x (fun u => ((bounded (F u)).sign (i u,d)).val)
  apply Fast.sumIndex (i := i) (fun u j => unary ((bounded (F u)).sign (j,d)).val) h.len t
  · intro V f j idx
    have s := (h.get V f (fun v => x (f v)) j (Fast.refl _ _) idx).2
    apply (s.value fun a => (a d).val).congr
    intro v
    exact congrArg Fin.val ((globalEdges Mix.family (F (f v))).old_sign (j v) d).symm
  · intro V f j idx
    obtain ⟨_,s⟩ := Count.split_fixed (Numbering.fin 2) (n := fun v => size (l (f v))) (i := j) idx
    apply (s.value fun a => (if d = 0 then a else neg a).val).congr
    intro v
    rw [second,bounded,new_sign]
    rfl

theorem Ready.split (h : Ready k x F) : Ready k x (fun u => bounded (F u)) := by
  have b := h.len.mul (.const _ _ 3)
  refine ⟨fun u => Nat.add_pos_left (h.pos u) _, h.len.add
    ((b.mul (.const _ _ ports)).mul (.const _ _ 2)),b,?_⟩
  intro V f z j src idx
  have s := h.pull (f := f) src
  exact ⟨s.address (i := j) idx,Selects.assemble (s.sign (i := j) idx)⟩

end CubicHP.Machine.Stack.Forms
