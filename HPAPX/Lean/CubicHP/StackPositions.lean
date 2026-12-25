module

public import CubicHP.StackTally

/-! Read clause positions and count all occurrences of one variable, retaining multiplicity. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Positions

open Amplify Clause Normalize
variable {U R : Type} {k : U → R} {x : U → Tape}
    {p : U → Problem} {o : ∀ u, Occ (p u).rows} {j : ∀ u, Fin (p u).vars}

def slots (p : Problem) : Numbering (Occ p.rows) :=
  (Numbering.fin p.rows).pair (Numbering.fin 3)

theorem unpack (i : Count k x (Games.atIndex (fun u => slots (p u)) o)) :
    Count k x (fun u => (o u).1.val) ∧ Selects k x (fun u => (o u).2) := by
  obtain ⟨a,b⟩ := Count.split_fixed (Numbering.fin 3) (n := fun u => (p u).rows)
    (i := fun u => finProdFinEquiv (o u)) i
  have eq (u : U) : (@finProdFinEquiv (p u).rows (Numbering.fin 3).n).symm
      (finProdFinEquiv (o u)) = o u := Equiv.symm_apply_apply _ _
  simp only [eq] at a b
  exact ⟨a,b⟩

theorem address (h : Supplies k x p)
    (i : Count k x (Games.atIndex (fun u => slots (p u)) o)) :
    Count k x (fun u => ((layout (p u)).var (o u)).val) := by
  obtain ⟨a,b⟩ := unpack (p := p) (o := o) i
  exact b (fun u d => unary ((p u).data.address (o u).1 d).val)
    (h.access (fun u => (o u).1) a).1

theorem match_var (h : Supplies k x p) (w : Count k x (fun u => (j u).val))
    (i : Count k x (Games.atIndex (fun u => slots (p u)) o)) :
    Fast k x (fun u => [decide ((layout (p u)).var (o u) = j u)]) := by
  apply ((address (o := o) h i).eq w).congr
  intro u
  simp [Fin.ext_iff]

theorem total (h : Supplies k x p) (w : Count k x (fun u => (j u).val)) :
    Count k x (fun u => (fiber (layout (p u)) (j u)).card) := by
  apply Count.filter (fun u => slots (p u)) (fun u e => (layout (p u)).var e = j u)
    (h.rows.mul (.const k x 3))
  intro V f z e src ix
  have q : Supplies _ _ (fun v => p (f v)) := src.trans (Fast.pull h f)
  exact match_var (j := fun v => j (f v)) (o := e) q (Pins.count_from w src) ix

end CubicHP.Machine.Stack.Positions
