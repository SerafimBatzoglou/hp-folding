module

public import CubicHP.StackSplitFormula

/-! Round arbitrary copies back to their original variables by the specified majority rule. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Forms

open Amplify Clause Constraint
variable {U R : Type} {k : U → R} {x : U → Tape}
    {l m : U → ℕ} {F : ∀ u, Formula (l u) (m u)}

open Normalize
variable {y : ∀ u, Assignment (l u * 3)}

def triples {n : ℕ} (a : Assignment (n * 3)) (i : Fin n) : Triple :=
  fun d => a (Edges.index (i,d))

theorem restore {n b : ℕ} (f : Formula n b) (pos : 0 < n) (a : Assignment (n*3)) :
    Normalize.back (problem f pos) (le_refl n) (triples a) = Edges.round f a := by
  have eq : copies (problem f pos) (le_refl n) (triples a) = a := by
    funext i
    obtain ⟨j,rfl⟩ := Edges.index.surjective i
    exact Normalize.bit_at (problem f pos) (le_refl n) (triples a) j
  exact congrArg (Edges.round f) eq

theorem Ready.unsplit (h : Ready k x F) (s : Fast k x (fun u => binary (List.ofFn (y u)))) :
    Fast k x (fun u => binary (List.ofFn (Edges.round (F u) (y u)))) := by
  have t : Positions.Labels k x (fun u => triples (y u)) := by
    intro V f z j src idx
    apply Selects.assemble
    intro d
    exact Games.bit_at (y := fun v => y (f v)) (j := fun v => Edges.index (j v,d))
      (src.trans (s.pull f)) ((Count.const _ _ d.val).add ((Count.const _ _ 3).mul idx))
  have g := Positions.recover (p := fun u => problem (F u) (h.pos u))
    (n := l) (fun u => le_refl (l u)) (fun u => triples (y u)) h.supply t
  exact g.congr fun u => congrArg (fun a => binary (List.ofFn a)) (restore (F u) (h.pos u) (y u))

end CubicHP.Machine.Stack.Forms
