module

public import CubicHP.StackSplitEdge

/-! Address the old literals and both directions of each appended consistency constraint. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Forms

open Amplify Clause Constraint
variable {U R : Type} {k : U → R} {x : U → Tape}
    {l m : U → ℕ} {F : ∀ u, Formula (l u) (m u)}

open Expansion Positions Edges

abbrev size (n : ℕ) := n * 3 * ports
def bounded {n v : ℕ} (f : Formula n v) := (globalEdges Mix.family f).splitFormula

theorem second {a b : ℕ} (j : Fin (b * 2)) :
    finSumFinEquiv (m := a) (.inr j) =
      extra a (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 :=
  congrArg (fun u => finSumFinEquiv (.inr u)) (finProdFinEquiv.apply_symm_apply j).symm

variable {i : ∀ u, Fin (l u + size (l u)*2)}

theorem Ready.address (h : Ready k x F) (t : Count k x (fun u => (i u).val)) (d : Fin 3) :
    Count k x (fun u => ((bounded (F u)).var (i u,d)).val) := by
  apply Fast.sumIndex (i := i) (fun u j => unary ((bounded (F u)).var (j,d)).val) h.len t
  · intro V f j idx
    apply ((Count.const _ _ d.val).add ((Count.const _ _ 3).mul idx)).congr
    intro v
    change _ = (((globalEdges Mix.family (F (f v))).splitFormula).var (original (j v),d)).val
    rw [old_var]
    rfl
  · intro V f j idx
    let e := fun v => (finProdFinEquiv.symm (j v)).1
    obtain ⟨a,_⟩ := Count.split_pair (i := j) idx (.const _ _ 2)
    have s := h.pull (f := f) (Fast.refl _ (fun v => x (f v)))
    obtain ⟨b,c⟩ := s.edge (e := e) a
    by_cases q : d = 0
    · apply b.congr
      intro v
      rw [second,bounded,new_var,ite_eq_left q]
    · apply c.congr
      intro v
      rw [second,bounded,new_var,ite_eq_right q]

end CubicHP.Machine.Stack.Forms
