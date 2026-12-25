module

public import CubicHP.StackSumIndex

/-! Both endpoints of a consistency edge, including loops and repeated original variables. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Forms

open Amplify Clause Constraint
variable {U R : Type} {k : U → R} {x : U → Tape}
    {l m : U → ℕ} {F : ∀ u, Formula (l u) (m u)}

open Expansion Positions
variable {o : ∀ u, Occ (l u)}

theorem Ready.dst (h : Ready k x F)
    (t : Count k x (fun u => (Edges.index (o u)).val)) (a : Fin ports) :
    Count k x (fun u => (Edges.index (target Mix.family (F u) (o u) a)).val) := by
  obtain ⟨row,pos⟩ := Positions.move (p := fun u => problem (F u) (h.pos u)) (o := o) h.supply t a
  exact (pos.value (fun b => b.1.val)).add ((Count.const _ _ 3).mul row)

theorem Ready.edge (h : Ready k x F)
    {e : ∀ u, Fin (l u * 3 * ports)} (t : Count k x (fun u => (e u).val)) :
    Count k x (fun u => (Edges.index ((globalEdges Mix.family (F u)).src (e u))).val) ∧
    Count k x (fun u => (Edges.index ((globalEdges Mix.family (F u)).dst (e u))).val) := by
  obtain ⟨b,c⟩ := Count.split_fixed (Numbering.fin ports) (n := fun u => l u * 3) (i := e) t
  let p := fun u => (serial.symm (e u)).1
  have s : Count k x (fun u => (Edges.index (p u)).val) := by
    apply b.congr
    intro u
    exact congrArg Fin.val (Edges.index.apply_symm_apply _).symm
  refine ⟨s,?_⟩
  exact c (fun u a => unary (Edges.index (target Mix.family (F u) (p u) a)).val)
    (h.dst (o := p) s)

end CubicHP.Machine.Stack.Forms
